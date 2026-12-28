import http.server
import json
import os
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name('tasks.py').resolve()
READINGS = SCRIPT.with_name('readings.py')


class QueueTests(unittest.TestCase):
    def test_empty_queue_checks(self):
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['git', 'init', '-q', directory], check=True)
            result = subprocess.run([sys.executable, str(SCRIPT), 'check'], cwd=directory, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)

TASK = '''---
title: A task – with a dash
milestone: 1
order: 1
status: open
needs:
size: small
touches: example.txt
check: tools/check.sh
---

## Goal

Do the work.

## Done when

- It works.

## Notes
'''


class RemoteQueueTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.origin = self.root / 'origin.git'
        self.a = self.root / 'a'
        self.b = self.root / 'b'
        self.git(self.root, 'init', '--bare', '-q', str(self.origin))
        self.git(self.root, 'clone', '-q', str(self.origin), str(self.a))
        self.git(self.a, 'config', 'user.name', 'Test')
        self.git(self.a, 'config', 'user.email', 'test@example.invalid')
        self.git(self.a, 'checkout', '-qb', 'main')
        (self.a / 'tasks').mkdir()
        (self.a / 'tasks' / 'alpha.md').write_text(TASK, encoding='utf-8')
        self.git(self.a, 'add', '.')
        self.git(self.a, 'commit', '-qm', 'Initial')
        self.git(self.a, 'push', '-q', '-u', 'origin', 'main')
        self.git(self.origin, 'symbolic-ref', 'HEAD', 'refs/heads/main')
        self.git(self.root, 'clone', '-q', str(self.origin), str(self.b))
        self.git(self.b, 'config', 'user.name', 'Test')
        self.git(self.b, 'config', 'user.email', 'test@example.invalid')

    def git(self, cwd, *args):
        return subprocess.run(['git', *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()

    def queue(self, cwd, *args, **env):
        return subprocess.run([sys.executable, str(SCRIPT), *args], cwd=cwd, capture_output=True, encoding='utf-8',
                              env={**os.environ, **env})

    def test_racing_claims_have_one_winner_ten_times(self):
        for _ in range(10):
            commands = [[sys.executable, str(SCRIPT), 'claim', 'alpha'] for _ in range(2)]
            processes = [subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) for cmd, cwd in zip(commands, (self.a, self.b))]
            results = [p.communicate() for p in processes]
            self.assertEqual([p.returncode for p in processes].count(0), 1, results)
            self.git(self.a, 'push', '-q', 'origin', ':refs/heads/task/alpha')
            for cwd in (self.a, self.b):
                self.git(cwd, 'checkout', '-q', 'main')
                subprocess.run(['git', 'branch', '-D', 'task/alpha'], cwd=cwd, capture_output=True)

    def test_release_preserves_work(self):
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 0)
        (self.a / 'work').write_text('work')
        self.git(self.a, 'add', 'work')
        self.git(self.a, 'commit', '-qm', 'Work')
        sha = self.git(self.a, 'rev-parse', 'HEAD')
        result = self.queue(self.a, 'release', 'alpha')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.git(self.origin, 'rev-parse', 'refs/heads/attempt/alpha-1'), sha)
        self.assertIn('Earlier attempt: git show origin/attempt/alpha-1:tasks/alpha.md\n',
                      self.queue(self.b, 'next').stdout)
        self.assertIn('Do the work.', self.git(self.b, 'show', 'origin/attempt/alpha-1:tasks/alpha.md'))

    def test_released_task_can_be_claimed_again_from_another_worktree(self):
        other = self.root / 'other'
        self.git(self.a, 'worktree', 'add', '-q', '--detach', str(other))
        for folder in (self.a, other, self.a):
            result = self.queue(folder, 'claim', 'alpha')
            self.assertEqual(result.returncode, 0, result.stderr)
            result = self.queue(folder, 'release', 'alpha')
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.git(self.a, 'branch', '--list', 'task/*'), '')
        self.assertEqual(self.git(self.a, 'rev-parse', 'HEAD'), self.git(self.a, 'rev-parse', 'origin/main'))

    def test_claim_keeps_commits_that_are_nowhere_else(self):
        self.git(self.a, 'switch', '-qc', 'task/alpha')
        self.git(self.a, 'commit', '-qm', 'Not pushed', '--allow-empty')
        self.git(self.a, 'switch', '-q', 'main')
        result = self.queue(self.a, 'claim', 'alpha')
        self.assertEqual(result.returncode, 1)
        self.assertIn('nowhere else', result.stderr)
        self.git(self.a, 'push', '-q', 'origin', 'task/alpha:attempt/alpha-1')
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 0)

    def test_claim_leaves_the_branch_of_another_worktree_alone(self):
        self.git(self.a, 'worktree', 'add', '-qb', 'task/alpha', str(self.root / 'other'))
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 3)
        self.assertEqual(self.git(self.a, 'branch', '--show-current'), 'main')

    def test_lost_race_goes_back_to_where_it_started(self):
        # a hook that lets somebody else claim the task just before the push arrives
        hook = self.a / '.git/hooks/pre-push'
        hook.parent.mkdir(exist_ok=True)
        hook.write_text('#!/bin/sh\ngit --git-dir="$PWD/../origin.git" branch task/alpha main\n')
        hook.chmod(0o755)
        self.git(self.a, 'switch', '-q', '--detach')
        before = self.git(self.a, 'rev-parse', 'HEAD')
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 3)
        self.assertEqual(self.git(self.a, 'rev-parse', 'HEAD'), before)
        self.assertEqual(self.git(self.a, 'branch', '--show-current'), '')
        self.assertEqual(self.git(self.a, 'branch', '--list', 'task/*'), '')

    def test_claimed_branch_follows_its_own_remote_branch(self):
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 0)
        upstream = self.git(self.a, 'rev-parse', '--abbrev-ref', 'task/alpha@{upstream}')
        self.assertEqual(upstream, 'origin/task/alpha')

    def add_beta(self):
        (self.a / 'tasks' / 'beta.md').write_text(TASK, encoding='utf-8')
        self.git(self.a, 'add', '.')
        self.git(self.a, 'commit', '-qm', 'One more')
        self.git(self.a, 'push', '-q')

    def test_a_folder_is_for_one_worker(self):
        self.add_beta()
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 0)
        result = self.queue(self.a, 'claim', 'beta')
        self.assertEqual(result.returncode, 1)
        self.assertIn('copy of your own', result.stderr)
        self.assertEqual(self.git(self.a, 'branch', '--show-current'), 'task/alpha')
        # once the work is merged and its branch deleted, the folder is free again
        self.git(self.b, 'push', '-q', 'origin', ':task/alpha')
        self.assertEqual(self.queue(self.a, 'claim', 'beta').returncode, 0)

    def test_list_shows_title_and_state(self):
        self.assertIn('alpha: A task – with a dash [ready]', self.queue(self.a, 'list').stdout)
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 0)
        self.assertIn('alpha: A task – with a dash [taken, last commit', self.queue(self.b, 'list').stdout)

    def test_a_task_says_that_it_will_need_a_reader(self):
        for path, needed in [('Matchmark/Trusted/A.lean', True), ('docs, Matchmark/Show.lean', True),
                             ('Matchmark/Trusted', True), ('Matchmark/Prove, Matchmark/Showcase.lean', False)]:
            (self.a / 'tasks' / 'alpha.md').write_text(TASK.replace('example.txt', path), encoding='utf-8')
            shown = self.queue(self.a, 'show', 'alpha', '--here').stdout
            self.assertEqual('another worker reads it' in shown, needed, path)

    def finish(self, path):
        """In `a`, takes the task, changes this file and marks the task as done."""
        self.assertEqual(self.queue(self.a, 'claim', 'alpha').returncode, 0)
        (self.a / path).parent.mkdir(parents=True, exist_ok=True)
        (self.a / path).write_text('changed\n')
        self.assertEqual(self.queue(self.a, 'done', 'alpha').returncode, 0)
        self.git(self.a, 'add', '.')
        self.git(self.a, 'commit', '-qm', 'Work')
        self.git(self.a, 'push', '-q')

    def test_finished_work_without_trusted_code_needs_no_reader(self):
        self.finish('Matchmark/Prove/A.lean')
        self.assertIn('[finished, not merged yet, last commit', self.queue(self.b, 'list').stdout)
        self.assertEqual(self.queue(self.b, 'next').returncode, 1)
        self.assertEqual(self.queue(self.b, 'read', 'alpha').returncode, 1)

    def test_one_reader_for_trusted_code(self):
        self.add_beta()
        self.finish('Matchmark/Trusted/A.lean')
        self.assertIn('[finished, needs a reader', self.queue(self.b, 'list').stdout)
        self.assertIn('tasks.py read alpha', self.queue(self.b, 'next').stdout)
        self.assertIn('claim beta', self.queue(self.b, 'next', '--no-reading').stdout)
        result = self.queue(self.b, 'read', 'alpha')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((self.b / 'Matchmark/Trusted/A.lean').read_text(), 'changed\n')
        self.assertIn('copy of your own', self.queue(self.b, 'claim', 'beta').stderr)
        # nobody else gets it now
        self.git(self.a, 'switch', '-q', 'main')
        self.assertEqual(self.queue(self.a, 'read', 'alpha').returncode, 1)
        self.assertIn('claim beta', self.queue(self.a, 'next').stdout)
        # a reader who changes something leaves the reading to the next one
        (self.b / 'Matchmark/Trusted/A.lean').write_text('repaired\n')
        self.git(self.b, 'commit', '-qam', 'Repair')
        self.git(self.b, 'push', '-q', 'origin', 'HEAD:task/alpha')
        self.assertEqual(self.queue(self.a, 'read', 'alpha').returncode, 0)
        subprocess.run([sys.executable, str(READINGS), 'add', 'Somebody', 'All of it.'], cwd=self.a, check=True, capture_output=True)
        self.git(self.a, 'add', '.')
        self.git(self.a, 'commit', '-qm', 'Reading')
        self.git(self.a, 'push', '-q', 'origin', 'HEAD:task/alpha')
        self.assertIn('[finished, not merged yet', self.queue(self.b, 'list').stdout)

    def make_fork(self):
        """`fork.git` and its clone `c`, set up as `gh repo fork --clone` does it."""
        self.fork, c = self.root / 'fork.git', self.root / 'c'
        self.git(self.root, 'clone', '-q', '--bare', str(self.origin), str(self.fork))
        self.git(self.root, 'clone', '-q', str(self.fork), str(c))
        self.git(c, 'remote', 'add', 'upstream', str(self.origin))
        self.git(c, 'config', 'user.name', 'Test')
        self.git(c, 'config', 'user.email', 'test@example.invalid')
        return c

    def test_a_task_is_taken_and_released_in_a_fork(self):
        c = self.make_fork()
        self.add_beta()  # the main branch of the fork does not have it
        result = self.queue(c, 'claim', 'beta')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("gh pr create --draft --title 'A task – with a dash'", result.stdout)
        self.assertEqual(self.git(c, 'rev-parse', 'HEAD~1'), self.git(self.origin, 'rev-parse', 'main'))
        self.assertEqual(self.git(c, 'rev-parse', '--abbrev-ref', '@{upstream}'), 'origin/task/beta')
        self.assertIn('Your fork has the branch task/beta already', self.queue(c, 'claim', 'beta').stderr)
        result = self.queue(c, 'release', 'beta')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.git(self.fork, 'branch', '--format=%(refname:short)').split(), ['attempt/beta-1', 'main'])
        self.assertEqual(self.git(self.origin, 'branch', '--format=%(refname:short)').split(), ['main'])
        self.assertEqual(self.git(c, 'rev-parse', 'HEAD'), self.git(self.origin, 'rev-parse', 'main'))

    def test_a_merged_branch_that_stays_in_a_fork_is_in_nobodys_way(self):
        c = self.make_fork()
        self.add_beta()
        self.assertEqual(self.queue(c, 'claim', 'alpha').returncode, 0)
        self.assertIn('copy of your own', self.queue(c, 'claim', 'beta').stderr)
        self.assertEqual(self.queue(self.a, 'done', 'alpha').returncode, 0)
        self.git(self.a, 'commit', '-qam', 'Alpha, merged')
        self.git(self.a, 'push', '-q')
        self.assertIn('alpha is done', self.queue(c, 'claim', 'alpha').stderr)
        result = self.queue(c, 'claim', 'beta')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_a_reading_is_not_taken_from_a_fork(self):
        c = self.make_fork()
        self.finish('Matchmark/Trusted/A.lean')
        self.assertIn('[finished, needs a reader', self.queue(c, 'list').stdout)
        result = self.queue(c, 'read', 'alpha')
        self.assertEqual(result.returncode, 1)
        self.assertIn('review of its pull request', result.stderr)

    def test_a_pull_request_from_a_fork_takes_a_task(self):
        self.add_beta()
        pulls = [{'number': number, 'head': {'ref': branch, 'repo': fork and {'full_name': fork}}} for number, branch, fork in [
            (9, 'task/alpha', 'one/matchmark'), (7, 'task/alpha', None), (5, 'task/beta', 'Some/Matchmark'), (3, 'main', 'one/matchmark')]]

        logins = []

        class GitHub(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                logins.append(self.headers['Authorization'])
                self.send_response(200 if self.path.startswith('/repos/some/matchmark/pulls?state=open') else 404)
                self.end_headers()
                self.wfile.write(json.dumps(pulls).encode())

            def log_message(self, *args):
                pass

        server = http.server.HTTPServer(('127.0.0.1', 0), GitHub)
        self.addCleanup(server.server_close)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.shutdown)
        self.git(self.b, 'config', f'url.{self.origin}.insteadOf', 'https://github.com/some/matchmark.git')
        self.git(self.b, 'remote', 'set-url', 'origin', 'https://github.com/some/matchmark.git')
        here = {'GITHUB_API_URL': f'http://127.0.0.1:{server.server_port}', 'GH_TOKEN': '', 'GITHUB_TOKEN': ''}
        self.queue(self.b, 'list', **{**here, 'GITHUB_TOKEN': 'secret'})
        result = self.queue(self.b, 'list', **here)
        self.assertEqual(logins, ['Bearer secret', None])
        self.assertIn('alpha: A task – with a dash [taken in a fork, pull request 7]', result.stdout, result.stderr)
        self.assertIn('beta: A task – with a dash [ready]', result.stdout)
        self.assertIn('claim beta', self.queue(self.b, 'next', **here).stdout)
        result = self.queue(self.b, 'claim', 'alpha', **here)
        self.assertEqual((result.returncode, result.stderr), (1, 'alpha is taken in a fork, pull request 7\n'))
        # without an answer the queue still works
        result = self.queue(self.b, 'list', GITHUB_API_URL=here['GITHUB_API_URL'] + '/nowhere')
        self.assertEqual(result.returncode, 0)
        self.assertIn('alpha: A task – with a dash [ready]', result.stdout)
        self.assertIn('GitHub did not say which tasks are taken in a fork: HTTP Error 404', result.stderr)

    def test_who_may_not_push_hears_about_forks(self):
        self.git(self.a, 'remote', 'set-url', '--push', 'origin', str(self.root / 'nowhere.git'))
        result = self.queue(self.a, 'claim', 'alpha')
        self.assertEqual(result.returncode, 1)
        self.assertIn('If you may not push here, work from a fork: see "From a fork" in CONTRIBUTING.md.', result.stderr)
        self.assertEqual(self.git(self.a, 'branch', '--show-current'), 'main')

    def test_dirty_tree_refused(self):
        (self.a / 'dirty').write_text('x')
        result = self.queue(self.a, 'claim', 'alpha')
        self.assertEqual(result.returncode, 1)
        self.assertIn('clean', result.stderr)

    def test_validation_and_prerequisites(self):
        a = self.a / 'tasks' / 'alpha.md'
        b = self.a / 'tasks' / 'beta.md'
        b.write_text(TASK.replace('needs:', 'needs: alpha'), encoding='utf-8')
        a.write_text(TASK.replace('needs:', 'needs: beta'), encoding='utf-8')
        self.assertIn('circle', self.queue(self.a, 'check').stderr)
        a.write_text(TASK.replace('size: small', 'size: small\nextra: no'), encoding='utf-8')
        self.assertIn('unknown', self.queue(self.a, 'check').stderr)
        a.write_bytes(TASK.replace('status: open', 'status: done').replace('\n', '\r\n').encode())
        result = self.queue(self.a, 'list', '--here', '--json')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)[1]['state'], 'ready')


if __name__ == '__main__':
    unittest.main()
