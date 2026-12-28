import contextlib
import http.server
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import threading
import unittest
from unittest import mock
from urllib.parse import unquote

import issues
import tasks

ROADMAP = '''# Roadmap

| Milestone | What a user can do at the end | State |
|---|---|---|
| [1. Start](#1-start) | Ask about short code | done |
| [2. Whole functions](#2-whole-functions) | Ask about loops | under way |
'''

TASK = '''---
title: {title}
milestone: 2
order: {order}
status: {status}
needs: {needs}
size: small
touches: {touches}
check: tools/check.sh
---

## Goal

A goal that
goes on, see [the page](../docs/page.md#top).

## Done when

- It works
  in every case.
- [Lean](https://lean-lang.org) agrees.

## Notes

Not for the issue.
'''


class FakeGitHub(http.server.BaseHTTPRequestHandler):
    """As much of GitHub as the tool uses. `there` has what it knows."""

    def answer(self, data, status=200):
        self.send_response(status)
        self.end_headers()
        self.wfile.write(json.dumps(data, default=list).encode())

    def handle_request(self):
        there, path = self.server.there, unquote(self.path.removeprefix('/repos/some/matchmark/').partition('?')[0])
        length = int(self.headers.get('Content-Length') or 0)
        data = json.loads(self.rfile.read(length)) if length else None
        if self.command != 'GET':
            self.server.writes.append((self.command, path))
        kind, _, rest = path.partition('/')
        number, _, more = rest.partition('/')
        if kind == 'issues' and number:
            issue = next(i for i in there['issues'] if i['number'] == int(number))
        if 'blocked_by' in more and self.command == 'GET':
            self.answer([i for i in there['issues'] if i['id'] in issue['needs']])
        elif 'blocked_by' in more:
            changed = {data['issue_id']} if data else {int(more.rpartition('/')[2])}
            issue['needs'] = issue['needs'] | changed if data else issue['needs'] - changed
            issue['issue_dependencies_summary'] = {'blocked_by': len(issue['needs'])}
            self.answer({})
        elif more == 'comments':
            issue['comments'].append(data['body'])
            self.answer({})
        elif more == 'labels':
            issue['labels'] += [{'name': name} for name in data['labels']]
            self.answer([])
        elif more == 'files':
            self.answer(there['pulls'][int(number)]['files'])
        elif kind == 'pulls':
            self.answer(there['pulls'][int(number)] if number else [])
        elif self.command == 'GET':
            self.answer(there[kind])
        else:
            if self.command == 'POST':
                old = {'number': len(there[kind]) + 1, 'state': 'open'}
                if kind == 'issues':
                    old.update(id=1000 + old['number'], comments=[], needs=set(), user={'login': 'github-actions[bot]'},
                               author_association='NONE')
                there[kind].append(old)
            elif kind == 'labels':
                old = next(label for label in there['labels'] if label['name'] == rest)
            else:
                old = next(item for item in there[kind] if item['number'] == int(number))
            if kind == 'issues':
                if 'labels' in data:
                    data['labels'] = [{'name': name} for name in data['labels']]
                if 'milestone' in data:
                    data['milestone'] = {'number': data['milestone']}
            old.update(data)
            self.answer(old)

    do_GET = do_POST = do_PATCH = do_DELETE = handle_request

    def log_message(self, *args):
        pass


class IssuesTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.origin, self.clone = Path(folder.name) / 'origin.git', Path(folder.name) / 'clone'
        subprocess.run(['git', 'init', '--bare', '-q', '-b', 'main', str(self.origin)], check=True)
        subprocess.run(['git', 'clone', '-q', str(self.origin), str(self.clone)], check=True, capture_output=True)
        self.git('switch', '-qc', 'main')
        self.git('config', 'user.name', 'Test')
        self.git('config', 'user.email', 'test@example.invalid')
        self.write('docs/roadmap.md', ROADMAP)
        self.task('first', order=1)
        self.task('second', order=2, needs='first', touches='README.md, Matchmark/Trusted/Claim.lean')
        self.push('Start')
        self.git('config', f'url.{self.origin}.insteadOf', 'https://github.com/some/matchmark.git')
        self.git('remote', 'set-url', 'origin', 'https://github.com/some/matchmark.git')

        self.server = http.server.HTTPServer(('127.0.0.1', 0), FakeGitHub)
        self.server.there = {'labels': [], 'milestones': [], 'issues': [], 'pulls': {}}
        self.server.writes = []
        self.addCleanup(self.server.server_close)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.addCleanup(self.server.shutdown)
        for change in (mock.patch.object(issues, 'PAUSE', 0), mock.patch.dict(os.environ, {
                'GITHUB_API_URL': f'http://127.0.0.1:{self.server.server_port}'})):
            change.start()
            self.addCleanup(change.stop)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(self.clone)
        tasks.home.cache_clear()
        self.addCleanup(tasks.home.cache_clear)

    def git(self, *args):
        return subprocess.run(['git', *args], cwd=self.clone, check=True, capture_output=True, encoding='utf-8').stdout

    def write(self, name, text):
        path = self.clone / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding='utf-8')

    def task(self, name, order=1, status='open', needs='', touches='Matchmark/Prove/Find.lean'):
        self.write(f'tasks/{name}.md', TASK.format(title=f'Do the {name}', order=order, status=status, needs=needs,
                                                   touches=touches))

    def push(self, message):
        self.git('add', '--all')
        self.git('commit', '-qm', message)
        self.git('push', '-q', 'origin', 'main')

    def run_tool(self, *args):
        """Runs the tool. Returns what it said last."""
        with mock.patch('sys.argv', ['issues.py', *args]), contextlib.redirect_stdout(io.StringIO()) as said:
            issues.main()
        return said.getvalue().splitlines()[-1]

    def issue(self, name):
        return next(i for i in self.server.there['issues'] if f'<!-- tasks/{name}.md -->' in (i['body'] or ''))

    def labels(self, name):
        return [label['name'] for label in self.issue(name)['labels']]

    def test_first_run_makes_everything_and_the_second_nothing(self):
        self.run_tool()
        self.assertEqual([(m['title'], m['state']) for m in self.server.there['milestones']],
                         [('1. Start', 'closed'), ('2. Whole functions', 'open')])
        self.assertEqual(self.server.there['milestones'][1]['description'],
                         'Ask about loops. [Roadmap](https://github.com/some/matchmark/blob/main/docs/roadmap.md'
                         '#2-whole-functions)')
        self.assertEqual({label['name'] for label in self.server.there['labels']}, set(issues.LABELS))
        first, second = self.issue('first'), self.issue('second')
        self.assertGreater(first['number'], second['number'])
        self.assertEqual((first['title'], first['milestone']), ('Do the first', {'number': 2}))
        self.assertEqual(self.labels('first'), ['area: proof search', 'size: small', 'status: ready'])
        self.assertEqual(self.labels('second'),
                         ['area: documentation', 'size: small', 'status: blocked', 'trusted code'])
        self.assertEqual((first['needs'], second['needs']), (set(), {first['id']}))
        self.assertEqual(self.run_tool(), '0 changes')

    def test_text_of_an_issue(self):
        self.run_tool()
        text = self.issue('first')['body']
        self.assertIn('\nA goal that goes on, see '
                      '[the page](https://github.com/some/matchmark/blob/main/docs/page.md#top).\n', text)
        self.assertIn('\n- It works in every case.\n- [Lean](https://lean-lang.org) agrees.\n', text)
        self.assertIn('claim first`', text)
        self.assertNotIn('Not for the issue', text)

    def test_code_and_paragraphs_keep_their_lines(self):
        text = 'One\ntwo:\n\n```\na\nb [c](d.md)\n```\n\nThree\nfour.\n\n1. Five\n   six\n2. Seven'
        self.assertEqual(issues.for_an_issue(text, 'https://x.org/tasks/a.md'),
                         'One two:\n\n```\na\nb [c](d.md)\n```\n\nThree four.\n\n1. Five six\n2. Seven')

    def test_dry_run_changes_nothing(self):
        self.assertRegex(self.run_tool('--dry-run'), r'^\d\d changes, none of them made$')
        self.assertEqual(self.server.writes, [])

    def test_taken_and_done(self):
        self.run_tool()
        self.git('push', '-q', 'origin', 'main:task/first')
        self.run_tool()
        self.assertIn('status: in progress', self.labels('first'))
        self.assertNotIn('status: ready', self.labels('first'))
        self.git('push', '-q', 'origin', ':task/first')
        self.task('first', status='done')
        self.push('Do the first (#7)')
        self.task('third', order=3)
        self.push('Something else (#8)')
        self.run_tool()
        first = self.issue('first')
        self.assertEqual((first['state'], first['state_reason'], first['comments']),
                         ('closed', 'completed', ['Done in #7.']))
        self.assertEqual(self.labels('first'), ['area: proof search', 'size: small'])
        self.assertIn('status: ready', self.labels('second'))
        self.assertEqual(self.run_tool(), '0 changes')
        self.task('first')
        self.push('Open it again')
        self.run_tool()
        self.assertEqual(self.issue('first')['state'], 'open')

    def test_task_that_is_gone_or_was_done_before(self):
        self.task('old', status='done')
        self.push('Old')
        self.run_tool()
        self.assertEqual(len(self.server.there['issues']), 2)
        (self.clone / 'tasks/second.md').unlink()
        self.push('Without the second')
        self.run_tool()
        self.assertEqual((self.issue('second')['state'], self.issue('second')['state_reason']),
                         ('closed', 'not_planned'))
        self.assertEqual(self.run_tool(), '0 changes')

    def test_what_people_add_stays(self):
        self.run_tool()
        issue = self.issue('first')
        changed = issue['body'].replace('goes on', 'was changed').replace('\n', '\r\n')
        issue['body'] = f'Before\r\n{changed}\r\nAfter'
        issue['labels'] += [{'name': 'good first issue'}, {'name': 'size: medium'}]
        self.run_tool()
        self.assertRegex(issue['body'], r'(?s)^Before\n<!-- .*A goal that goes on.* -->\nAfter$')
        self.assertEqual(self.labels('first'),
                         ['area: proof search', 'good first issue', 'size: small', 'status: ready'])

    def test_mark_of_a_stranger_does_not_count(self):
        stranger = {'number': 1, 'id': 1, 'title': 'Mine', 'state': 'open', 'labels': [], 'milestone': None,
                    'body': '<!-- tasks/first.md -->\n<!-- end -->', 'user': {'login': 'stranger'},
                    'author_association': 'NONE', 'needs': set()}
        self.server.there['issues'].append(dict(stranger))
        self.run_tool()
        self.assertEqual(self.server.there['issues'][0], stranger)
        self.assertEqual([i['title'] for i in self.server.there['issues'][1:]], ['Do the second', 'Do the first'])

    def test_needs_that_changed(self):
        self.run_tool()
        self.task('second', order=2)
        self.push('It needs nothing')
        self.run_tool()
        self.assertEqual(self.issue('second')['needs'], set())
        self.assertEqual(self.run_tool(), '0 changes')

    def test_labels_of_merged_pull_requests(self):
        def pull(number, files, *labels, branch='change', merged='then'):
            self.server.there['issues'].append({
                'number': number, 'id': number, 'state': 'closed', 'title': 'A change', 'body': None, 'milestone': None,
                'labels': [{'name': name} for name in labels], 'pull_request': {'merged_at': merged}})
            self.server.there['pulls'][number] = {
                'head': {'ref': branch}, 'files': [{'filename': name, 'changes': n} for name, n in files]}
        pull(1, [('Tests/Find.lean', 90), ('docs/how-it-works.md', 5), ('Matchmark/Prove/Find.lean', 9)])
        pull(2, [('Matchmark/Trusted/RV32.lean', 1), ('tasks/first.md', 50)])
        pull(3, [('tasks/first.md', 50)])
        pull(4, [('README.md', 1)], merged=None)
        pull(5, [('README.md', 1)], 'area: examples')
        pull(6, [('examples/a.json', 90), ('Matchmark/Prove/Find.lean', 1)], branch='task/first')
        self.run_tool()
        self.assertEqual([[label['name'] for label in item['labels']] for item in self.server.there['issues'][:6]],
                         [['area: proof search'], ['area: processor models', 'trusted code'], ['area: project tools'],
                          [], ['area: examples'], ['area: proof search']])
        self.assertEqual(self.run_tool(), '0 changes')

    def test_every_open_task_here_has_a_text(self):
        os.chdir(Path(issues.__file__).parent.parent)
        for task in tasks.load(True).values():
            text = issues.marked_text(task, 'https://github.com/some/matchmark/blob/main/')
            self.assertEqual(issues.MARKED.search(text)[1], task['id'])
            self.assertIsNone(re.search(r'\]\((?!https://)', text), task['id'])


if __name__ == '__main__':
    unittest.main()
