#!/usr/bin/env python3
"""Shows the roadmap and the tasks on GitHub: its milestones, an issue for each open task, and labels.

The files on `main` are the source, and GitHub follows them. In an issue this writes the title, the milestone,
the labels below, what the issue waits for, and the text between two marks. Other text and other labels stay.
It takes the login from GH_TOKEN or GITHUB_TOKEN.
"""
import argparse
import collections
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

import links
import readings
import tasks

AREAS = [  # a file belongs to the first area that names it or its folder, and to the last one if none does
    ('proof search', 'Finds differences and proofs', ['Matchmark/Prove']),
    ('processor models', 'What instructions do, and the comparison with other tools',
     ['Matchmark/Trusted/RV32.lean', 'Matchmark/Trusted/Armv6M.lean', 'tools/model_check.py',
      'tools/arm_model_check.py', 'tools/arm_decode_check.py', 'tools/plant_mistakes.py', 'docs/model-check.md']),
    ('trusted core', 'What a verdict rests on',
     ['Matchmark/Trusted', 'tools/audit.lean', 'tools/readings.py', 'lean-toolchain', 'docs/readings',
      'docs/trusted-base.md']),
    ('command line', 'Claim files, certificates and the program itself',
     ['Matchmark', 'Main.lean', 'docs/claim-file.md', 'docs/certificate.md']),
    ('examples', 'Pairs of code with a known answer, and benchmarks',
     ['examples', 'benchmarks', 'tools/examples.py', 'tools/pairs.py', 'tools/stages.py']),
    ('research', 'The design, processors and other tools', ['docs/research', 'docs/design']),
    ('documentation', 'Guides and reference pages', ['docs', 'README.md', 'SECURITY.md']),
    ('project tools', 'Checks, releases and the work queue', []),
]
STATUS = {'ready': 'status: ready', 'taken': 'status: in progress', 'waiting': 'status: blocked',
          'blocked': 'status: blocked'}
LABELS = {
    **{f'area: {name}': ('c5def5', about) for name, about, _ in AREAS},
    'size: small': ('ededed', 'A small change'),
    'size: medium': ('cfd3d7', 'One full sitting'),
    'status: ready': ('0e8a16', 'Nothing is in its way, and nobody works on it'),
    'status: in progress': ('fbca04', 'Somebody works on it'),
    'status: blocked': ('e99695', 'Waits for another task, or for something outside of the project'),
    'trusted code': ('5319e7', 'Somebody who did not write it reads it before it is merged'),
}
OURS = re.compile(r'(area|size|status): |trusted code$')
MILESTONE = re.compile(r'^\| \[(\d+)\. (.+?)\]\(#(.+?)\) \| (.+?) \| (.+?) \|$', re.M)
MARKED = re.compile(r'^<!-- tasks/([a-z0-9-]+)\.md -->$.*?^<!-- end -->$', re.M | re.S)
PAUSE = 1  # seconds after each change, as GitHub asks for


class GitHub:
    """The repository on GitHub. A dry run says what it would change, and changes nothing."""

    def __init__(self, name, dry_run):
        self.address = f"{os.environ.get('GITHUB_API_URL', 'https://api.github.com')}/repos/{name}/"
        self.token = os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN')
        self.dry_run = dry_run
        self.changes = 0

    def ask(self, method, path, data=None):
        request = urllib.request.Request(self.address + path, json.dumps(data).encode() if data else None,
                                         {'Accept': 'application/vnd.github+json'}, method=method)
        if self.token:
            request.add_header('Authorization', f'Bearer {self.token}')
        with urllib.request.urlopen(request, timeout=30) as answer:
            return json.loads(answer.read() or 'null')

    def all(self, path):
        """A list with all its pages."""
        found, page, sign = [], 1, '&' if '?' in path else '?'
        while len(found) == 100 * (page - 1):
            found += self.ask('GET', f'{path}{sign}per_page=100&page={page}')
            page += 1
        return found

    def change(self, what, method, path, data=None):
        """Changes something, says what, and returns GitHub's answer. A dry run has no answer."""
        print(what)
        self.changes += 1
        if self.dry_run:
            return None
        answer = self.ask(method, path, data)
        time.sleep(PAUSE)
        return answer

    def bring(self, what, path, old, wanted):
        """Changes what is different, or makes what is missing. Returns how it is afterwards."""
        if not old:
            return self.change(f'{what}: new', 'POST', path.partition('/')[0], wanted)
        new = {key: value for key, value in wanted.items() if old[key] != value}
        return new and self.change(f"{what}: {', '.join(new)}", 'PATCH', path, new) or old


def bring_labels(github):
    there = {label['name']: label for label in github.all('labels')}
    for name, (color, about) in LABELS.items():
        github.bring(f'label "{name}"', 'labels/' + urllib.parse.quote(name), there.get(name),
                     {'name': name, 'color': color, 'description': about})


def bring_milestones(github, roadmap, pages):
    """One milestone for each row of the roadmap's table. Returns the numbers that GitHub gave to them."""
    there = {milestone['title'].partition('.')[0]: milestone for milestone in github.all('milestones?state=all')}
    numbers = {}
    for number, name, anchor, gain, state in MILESTONE.findall(roadmap):
        old = there.get(number, {})
        new = github.bring(f'milestone {number}', f"milestones/{old.get('number')}", old, {
            'title': f'{number}. {name}',
            'description': f'{gain}. [Roadmap]({pages}docs/roadmap.md#{anchor})',
            'state': 'closed' if state == 'done' else 'open'})
        numbers[int(number)] = new and new['number']
    return numbers


def within(path, places):
    """Is this one of these files, or in one of these folders?"""
    return any(path == place or path.startswith(place + '/') for place in places)


def area(path):
    """The label for the area that a file belongs to."""
    return 'area: ' + next((name for name, _, places in AREAS if within(path, places)), AREAS[-1][0])


def touched(task):
    """The files and folders that a task changes, the most important one first."""
    return [path.strip() for path in task['touches'].split(',')]


def names(item):
    return [label['name'] for label in item['labels']]


def for_an_issue(text, page):
    """Text of a page as an issue needs it. GitHub shows the line breaks of an issue, so a paragraph becomes
    one line. An issue has no folder that a link could start from, so links become whole addresses."""
    parts = re.split(r'(^ *```.*?^ *```$)', text.strip(), flags=re.M | re.S)
    for i in range(0, len(parts), 2):  # the others are code
        parts[i] = re.sub(r'(?<=\S)\n(?!\s*([-*+>] |\||\d+\. |$))\s*', ' ', parts[i], flags=re.M)
        parts[i] = links.LINK.sub(lambda link: f']({urllib.parse.urljoin(page, link[1])})', parts[i])
    return ''.join(parts)


def marked_text(task, pages):
    """What this writes into the issue of a task, between the two marks."""
    page = f"{pages}tasks/{task['id']}.md"
    goal, done_when = re.search(r'^## Goal\s*$(.*?)^## Done when\s*$(.*?)^## Notes\s*$', task['text'],
                                re.M | re.S).groups()
    return f"""<!-- tasks/{task['id']}.md -->
{for_an_issue(goal, page)}

### Done when

{for_an_issue(done_when, page)}

### How to take it

`python3 tools/tasks.py claim {task['id']}` takes the task, also [from a fork]({pages}CONTRIBUTING.md#from-a-fork). \
[Its file]({page}) has notes for the work, the files that it touches and the check that has to pass.
<!-- end -->"""


def find_issues(items):
    """The issue of each task that has one."""
    found = {}
    for issue in sorted(items, key=lambda issue: issue['number']):
        issue['body'] = (issue['body'] or '').replace('\r\n', '\n')
        marked = MARKED.search(issue['body'])
        # everybody can write an issue with such a mark
        ours = (issue['author_association'] in ('OWNER', 'MEMBER', 'COLLABORATOR')
                or issue['user']['login'] == 'github-actions[bot]')
        if marked and ours:
            found.setdefault(marked[1], issue)
    return found


def bring_issue(github, task, issue, milestone, pages):
    """The issue of a task that is not done."""
    labels = {area(touched(task)[0]), f"size: {task['size']}", STATUS[task['state']]}
    if any(within(path, readings.FILES) for path in touched(task)):
        labels.add('trusted code')
    wanted = {'title': task['title'], 'body': marked_text(task, pages), 'milestone': milestone}
    old = None
    if issue:
        wanted['body'] = MARKED.sub(lambda _: marked_text(task, pages), issue['body'], count=1)
        wanted['state'] = 'open'
        labels.update(name for name in names(issue) if not OURS.match(name))
        old = {**issue, 'milestone': (issue['milestone'] or {}).get('number'), 'labels': sorted(names(issue))}
    wanted['labels'] = sorted(labels)
    return github.bring(f"issue for {task['id']}", f"issues/{old and old['number']}", old, wanted)


def bring_issues(github, queue, milestones, pages, items):
    issues = find_issues(items)
    for task in reversed(queue):  # GitHub shows the newest issue first
        issue = issues.get(task['id'])
        if task['state'] != 'done':
            issues[task['id']] = bring_issue(github, task, issue, milestones[task['milestone']], pages)
        elif issue and issue['state'] == 'open':
            close(github, issue, 'completed', done_in(task['id']))
    for name in sorted(issues.keys() - {task['id'] for task in queue}):
        if issues[name]['state'] == 'open':
            close(github, issues[name], 'not_planned')
    for task in queue:
        if task['state'] != 'done' and issues[task['id']]:
            connect(github, issues[task['id']], [issues[name] for name in task['waiting'] if issues[name]])


def done_in(name):
    """The pull request that marked a task as done. The title of its commit on `main` ends with its number."""
    title = tasks.git('log', '-1', '--format=%s', '-S', 'status: done', f'{tasks.home()}/main', '--',
                      f'tasks/{name}.md').stdout.strip()
    number = re.search(r'\((#\d+)\)$', title)
    return number and f'Done in {number[1]}.'


def close(github, issue, reason, comment=None):
    path = f"issues/{issue['number']}"
    if comment:
        github.change(f'{path}: {comment}', 'POST', f'{path}/comments', {'body': comment})
    github.change(f'{path}: closed as {reason}', 'PATCH', path, {
        'state': 'closed', 'state_reason': reason,
        'labels': [name for name in names(issue) if not name.startswith('status: ')]})


def connect(github, issue, needs):
    """Says on GitHub which open issues this one waits for."""
    if not needs and not (issue.get('issue_dependencies_summary') or {}).get('blocked_by'):
        return
    path = f"issues/{issue['number']}/dependencies/blocked_by"
    wanted = {need['id']: need['number'] for need in needs}
    there = {need['id']: need['number'] for need in github.all(path) if need['state'] == 'open'}
    for need in sorted(wanted.keys() - there.keys()):
        github.change(f"issues/{issue['number']}: waits for {wanted[need]}", 'POST', path, {'issue_id': need})
    for need in sorted(there.keys() - wanted.keys()):
        github.change(f"issues/{issue['number']}: no longer waits for {there[need]}", 'DELETE', f'{path}/{need}')


def label_pull_requests(github, queue, items):
    """A merged pull request gets the area of its task, or the one in which it changes most. Release notes are
    sorted by these labels."""
    known = {task['id']: task for task in queue}
    for item in items:
        if not item['pull_request']['merged_at'] or any(name.startswith('area: ') for name in names(item)):
            continue
        pull = f"pulls/{item['number']}"
        branch, files = github.ask('GET', pull)['head']['ref'], github.all(f'{pull}/files')
        task = branch.startswith('task/') and known.get(branch.removeprefix('task/'))
        lines = collections.Counter()
        for file in files:
            # tests and tasks go with a change, and are seldom what it is about
            aside = within(file['filename'], ['Tests', 'tasks'])
            lines[area(file['filename'])] += 0 if aside else file['changes']
        labels = [area(touched(task)[0]) if task else lines.most_common(1)[0][0]]
        if any(within(file['filename'], readings.FILES) for file in files):
            labels.append('trusted code')
        github.change(f"{pull}: {', '.join(labels)}", 'POST', f"issues/{item['number']}/labels", {'labels': labels})


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--dry-run', action='store_true', help='say what would change, and change nothing')
    dry_run = parser.parse_args().dry_run
    name = tasks.repository()
    if not name:
        raise SystemExit(f'The remote {tasks.home()} is not on GitHub.')
    pages = f'https://github.com/{name}/blob/main/'
    queue = tasks.decorate(tasks.load(False), tasks.remote_refs(tasks.home()), tasks.claims_from_forks())
    roadmap = tasks.git('show', f'{tasks.home()}/main:docs/roadmap.md').stdout
    github = GitHub(name, dry_run)
    try:
        bring_labels(github)
        milestones = bring_milestones(github, roadmap, pages)
        items = github.all('issues?state=all')
        bring_issues(github, queue, milestones, pages, [item for item in items if 'pull_request' not in item])
        label_pull_requests(github, queue, [item for item in items if 'pull_request' in item])
    except urllib.error.HTTPError as error:
        raise SystemExit(f'{error.url}: {error}\n{error.read().decode()}')
    print(f'{github.changes} changes' + (', none of them made' if dry_run else ''))


if __name__ == '__main__':
    main()
