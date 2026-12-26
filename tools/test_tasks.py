import subprocess
import sys
import tempfile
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

    def queue(self, cwd, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args], cwd=cwd, capture_output=True, encoding='utf-8')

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
        self.assertEqual(__import__('json').loads(result.stdout)[1]['state'], 'ready')


if __name__ == '__main__':
    unittest.main()
