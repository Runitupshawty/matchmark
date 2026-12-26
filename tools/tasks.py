#!/usr/bin/env python3
"""A small Git-backed queue. The remote branch is the claim lock."""
import argparse
import json
import re
import secrets
import subprocess
import sys
import time
from pathlib import Path

import readings

ID = re.compile(r'^[a-z0-9]+(?:-[a-z0-9]+)*$')
KEYS = {'title', 'milestone', 'order', 'status', 'needs', 'size', 'touches', 'check'}
DAY = 24 * 60 * 60
FINISHED = {'unread': 'needs a reader', 'reading': 'somebody reads it', 'finished': 'not merged yet'}


class Broken(Exception):
    pass


class Unavailable(Exception):
    pass


# so that commit text and file names are read the same way on every system
sys.stdout.reconfigure(encoding='utf-8')
sys.stderr.reconfigure(encoding='utf-8')


def git(*args, check=True):
    p = subprocess.run(['git', *args], encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if check and p.returncode:
        raise Unavailable(p.stderr.strip() or 'git command failed')
    return p


def parse(name, text):
    if not ID.fullmatch(name):
        raise Broken(f'{name}: invalid task id')
    lines = text.splitlines()
    if not lines or lines[0] != '---' or '---' not in lines[1:]:
        raise Broken(f'{name}: missing header')
    end = lines.index('---', 1)
    data = {}
    for line in lines[1:end]:
        if ':' not in line:
            raise Broken(f'{name}: invalid header line')
        key, value = line.split(':', 1)
        if key not in KEYS or key in data:
            raise Broken(f'{name}: unknown or repeated key {key}')
        data[key] = value.strip()
    if set(data) != KEYS:
        raise Broken(f'{name}: missing keys: {", ".join(sorted(KEYS - set(data)))}')
    for key in ('title', 'touches', 'check'):
        if not data[key]:
            raise Broken(f'{name}: {key} is empty')
    for key in ('milestone', 'order'):
        if not re.fullmatch(r'[0-9]+', data[key]):
            raise Broken(f'{name}: {key} must be a whole number')
        data[key] = int(data[key])
    if data['status'] not in ('open', 'blocked', 'done') or data['size'] not in ('small', 'medium'):
        raise Broken(f'{name}: invalid status or size')
    data['needs'] = [x.strip() for x in data['needs'].split(',') if x.strip()]
    if any(not ID.fullmatch(x) for x in data['needs']):
        raise Broken(f'{name}: invalid prerequisite')
    body = '\n'.join(lines[end + 1:])
    sections = list(re.finditer(r'^## (Goal|Done when|Notes)\s*$', body, re.M))
    if [m.group(1) for m in sections] != ['Goal', 'Done when', 'Notes']:
        raise Broken(f'{name}: expected Goal, Done when and Notes sections in order')
    for i in (0, 1):
        if not body[sections[i].end():sections[i + 1].start()].strip():
            raise Broken(f'{name}: {sections[i].group(1)} is empty')
    data.update(id=name, text=text)
    return data


def load(here):
    files = {}
    if here:
        for path in Path('tasks').glob('*.md'):
            if path.name != 'README.md' and not path.name.startswith('_'):
                files[path.stem] = path.read_text(encoding='utf-8')
    else:
        git('fetch', '--quiet', 'origin', '+refs/heads/main:refs/remotes/origin/main')
        paths = git('ls-tree', '-r', '--name-only', 'origin/main', '--', 'tasks').stdout.splitlines()
        for path in paths:
            p = Path(path)
            if p.parent.as_posix() == 'tasks' and p.suffix == '.md' and p.name != 'README.md' and not p.name.startswith('_'):
                files[p.stem] = git('show', 'origin/main:' + path).stdout
    tasks = {name: parse(name, text) for name, text in files.items()}
    seen, visiting = set(), set()
    def visit(name):
        if name in visiting:
            raise Broken(f'{name}: circle in needs')
        if name in seen:
            return
        visiting.add(name)
        task = tasks[name]
        for need in task['needs']:
            if need not in tasks:
                raise Broken(f'{name}: missing prerequisite {need}')
            visit(need)
            if task['status'] == 'done' and tasks[need]['status'] != 'done':
                raise Broken(f'{name}: done task needs unfinished {need}')
        visiting.remove(name)
        seen.add(name)
    for name in tasks:
        visit(name)
    return tasks


def remote_refs():
    refs = {}
    for line in git('ls-remote', '--heads', 'origin', 'task/*', 'attempt/*').stdout.splitlines():
        sha, ref = line.split('\t')
        refs[ref[len('refs/heads/'):]] = sha
    return refs


def decorate(tasks, refs):
    for task in tasks.values():
        task['attempts'] = sorted(x for x in refs if re.fullmatch(r'attempt/' + re.escape(task['id']) + r'-[0-9]+', x))
        task['waiting'] = [x for x in task['needs'] if tasks[x]['status'] != 'done']
        if task['status'] != 'open':
            task['state'] = task['status']
        elif 'task/' + task['id'] in refs:
            task['state'] = 'taken'
        elif task['waiting']:
            task['state'] = 'waiting'
        else:
            task['state'] = 'ready'
    return sorted(tasks.values(), key=lambda t: (t['milestone'], t['order'], t['id']))


def look(task, sha):
    """How far a taken task is. Finished means that its own branch marks it as done."""
    commit = git('show', '-s', '--format=%cr%n%ct%n%s', sha, check=False)
    if commit.returncode:
        return
    task['last_commit_age'], when, subject = commit.stdout.splitlines()
    try:
        if parse(task['id'], git('show', f"{sha}:tasks/{task['id']}.md").stdout)['status'] != 'done':
            return
        unread = readings.unread(sha)
    except (Broken, Unavailable, readings.Unavailable):
        return
    if not unread:
        task['state'] = 'finished'
    elif subject == 'Read ' + task['id'] and time.time() - int(when) < DAY:
        task['state'] = 'reading'
    else:
        task['state'] = 'unread'


def show_attempts(task):
    """For each earlier attempt the command that shows what it learned."""
    if task['attempts']:
        git('fetch', '--quiet', 'origin',
            *(f'+refs/heads/{branch}:refs/remotes/origin/{branch}' for branch in task['attempts']))
    for branch in task['attempts']:
        print(f"Earlier attempt: git show origin/{branch}:tasks/{task['id']}.md")


def display(task):
    print(task['text'], end='' if task['text'].endswith('\n') else '\n')
    touches = [path.strip() + '/' for path in task['touches'].split(',')]
    if any(path.startswith(name + '/') for path in touches for name in readings.FILES):
        print('\nTouches trusted code: another worker reads it before it is merged (see AGENTS.md).')
    show_attempts(task)
    print('Claim: python3 tools/tasks.py claim ' + task['id'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='command', required=True)
    for command in ('list', 'next'):
        p = subs.add_parser(command)
        p.add_argument('--json', action='store_true')
        p.add_argument('--here', action='store_true')
        if command == 'next':
            p.add_argument('--no-reading', action='store_true')
    for command in ('show', 'claim', 'read', 'done', 'release'):
        p = subs.add_parser(command)
        p.add_argument('id')
        if command in ('show', 'claim'):
            p.add_argument('--here', action='store_true')
    subs.add_parser('check')
    args = parser.parse_args()
    if args.command == 'check':
        load(True)
        print('Task files are valid.')
        return 0
    if args.command == 'done':
        tasks = load(True)
        if args.id not in tasks:
            raise Unavailable('No such task: ' + args.id)
        path = Path('tasks') / (args.id + '.md')
        text = path.read_bytes()
        text, count = re.subn(rb'(?m)^status:[^\r\n]*', b'status: done', text, count=1)
        if count != 1:
            raise Broken('Could not update status')
        path.write_bytes(text)
        print('Marked as done. Commit it with your work, push, and open a pull request.')
        return 0
    if args.command == 'release':
        release(args.id)
        return 0
    here = getattr(args, 'here', False)
    tasks = load(here)
    refs = remote_refs() if not here or args.command == 'claim' else {}
    ordered = decorate(tasks, refs)
    if args.command in ('list', 'next', 'read') and any(t['state'] == 'taken' for t in ordered):
        git('fetch', '--quiet', 'origin', '+refs/heads/task/*:refs/remotes/origin/task/*')
        for task in ordered:
            if task['state'] == 'taken':
                look(task, refs['task/' + task['id']])
    if args.command == 'list':
        if args.json:
            print(json.dumps(ordered, indent=2))
        else:
            for milestone in sorted({t['milestone'] for t in ordered}):
                group = [t for t in ordered if t['milestone'] == milestone]
                print(f"Milestone {milestone}: {sum(t['state'] == 'done' for t in group)} of {len(group)} done")
                for t in group:
                    suffix = ': ' + ', '.join(t['waiting']) if t['state'] == 'waiting' else ''
                    if 'last_commit_age' in t:
                        suffix = ', last commit ' + t['last_commit_age']
                    state = 'finished, ' + FINISHED[t['state']] if t['state'] in FINISHED else t['state']
                    print(f"  {t['id']}: {t['title']} [{state}{suffix}]")
        return 0
    if args.command == 'next':
        wanted = ['ready'] if args.no_reading else ['unread', 'ready']
        task = next((t for state in wanted for t in ordered if t['state'] == state), None)
        if not task:
            raise Unavailable('No task is ready.')
        if args.json:
            print(json.dumps(task, indent=2))
        elif task['state'] == 'unread':
            print(f"{task['id']} is finished and changes trusted code, which nobody has read yet.\n"
                  f"Take the reading, unless you wrote it: python3 tools/tasks.py read {task['id']}\n"
                  'The next task without a reading: python3 tools/tasks.py next --no-reading')
        else:
            display(task)
        return 0
    if args.id not in tasks:
        raise Unavailable('No such task: ' + args.id)
    task = tasks[args.id]
    if args.command == 'show':
        display(task)
        return 0
    if args.command == 'read':
        if task['state'] != 'unread':
            raise Unavailable(f"{args.id} does not wait for a reader: "
                              + FINISHED.get(task['state'], task['state']))
        read(args.id, refs)
        return 0
    if task['state'] != 'ready':
        raise Unavailable(f"{args.id} is {task['state']}" + (': ' + ', '.join(task['waiting']) if task['waiting'] else ''))
    show_attempts(task)
    claim(args.id, refs)
    return 0


def free_folder(refs, wanted):
    """Stops if somebody may be at work in this folder. Returns the branch that it is on."""
    current = git('branch', '--show-current').stdout.strip()
    theirs = re.sub('^read/', 'task/', current)
    if theirs in refs and theirs != wanted:
        raise Unavailable(f'This folder is on {current}, which is not merged yet. If somebody else works here, '
                          'use a copy of your own.\nIf it is yours and you are done with it: '
                          'git switch --detach origin/main')
    if git('status', '--porcelain').stdout.strip():
        raise Unavailable('Working tree must be clean: commit your changes. If they are not yours, somebody '
                          'else works in this folder; use a copy of your own.')
    return current


def claim(name, refs):
    branch = 'task/' + name
    current = free_folder(refs, branch)
    back = [current] if current else ['--detach', git('rev-parse', 'HEAD').stdout.strip()]
    created = current != branch
    if created:
        # a branch that an earlier attempt left here is replaced if its commits are on origin too
        left = git('rev-parse', '--quiet', '--verify', 'refs/heads/' + branch, check=False).stdout.strip()
        if left and not git('branch', '--remotes', '--contains', left).stdout.strip():
            raise Unavailable(f'The local branch {branch} has commits that are nowhere else. '
                              'Push them to another branch or delete it.')
        if git('switch', '--no-track', '-C', branch, 'origin/main', check=False).returncode:
            print(f'Another worktree here is on {branch}.', file=sys.stderr)
            raise SystemExit(3)
    old = git('rev-parse', 'HEAD').stdout.strip()
    git('commit', '--quiet', '--allow-empty', '-m', 'Claim ' + name, '-m', 'Token: ' + secrets.token_hex(32))
    result = git('push', '--porcelain', '--set-upstream', '--force-with-lease=refs/heads/' + branch + ':',
                 'origin', 'HEAD:refs/heads/' + branch, check=False)
    if result.returncode:
        git('reset', '--hard', old)
        if created:
            git('switch', '--quiet', *back)
            git('branch', '-D', branch)
        if branch in remote_refs():
            print('Someone else claimed ' + name + ' first.', file=sys.stderr)
            return_code = 3
        else:
            print(result.stderr.strip() or 'Push failed.', file=sys.stderr)
            return_code = 1
        raise SystemExit(return_code)
    print('Claimed ' + name)


def read(name, refs):
    """Takes a reading with an empty commit on the branch of the task. Only one reader can push it."""
    branch, copy = 'task/' + name, 'read/' + name
    sha = refs[branch]
    free_folder(refs, branch)
    git('switch', '--quiet', '--no-track', '-C', copy, sha)
    git('commit', '--quiet', '--allow-empty', '-m', 'Read ' + name, '-m', 'Token: ' + secrets.token_hex(32))
    result = git('push', '--porcelain', '--force-with-lease=refs/heads/' + branch + ':' + sha,
                 'origin', 'HEAD:refs/heads/' + branch, check=False)
    if result.returncode:
        git('checkout', '--quiet', '-')
        git('branch', '-D', copy)
        moved = remote_refs().get(branch) != sha
        print('Someone else was first, or the work goes on.' if moved else result.stderr.strip(), file=sys.stderr)
        raise SystemExit(3 if moved else 1)
    print(f'This is {copy}, a copy of {branch}. "Reading trusted code" in AGENTS.md says how a reading goes.\n'
          'What changed:       git diff origin/main... -- $(python3 tools/readings.py files)\n'
          f'How to push to it:  git push origin HEAD:{branch}')


def release(name):
    if not ID.fullmatch(name):
        raise Broken('Invalid task id')
    branch = 'task/' + name
    refs = remote_refs()
    if branch not in refs:
        raise Unavailable('No remote claim for ' + name)
    sha = refs[branch]
    if git('branch', '--show-current').stdout.strip() != branch:
        raise Unavailable('Switch to ' + branch + ' first')
    if git('status', '--porcelain').stdout.strip():
        raise Unavailable('Commit your work before releasing.')
    git('fetch', '--quiet', 'origin', 'refs/heads/' + branch)
    if git('merge-base', '--is-ancestor', sha, 'HEAD', check=False).returncode:
        raise Unavailable('Remote claim is not an ancestor of your work.')
    n = 1
    while True:
        attempt = f'attempt/{name}-{n}'
        if attempt in refs:
            n += 1
            continue
        result = git('push', '--porcelain', '--force-with-lease=refs/heads/' + attempt + ':', 'origin', 'HEAD:refs/heads/' + attempt, check=False)
        if result.returncode == 0:
            break
        refs = remote_refs()
        if attempt not in refs:
            raise Unavailable(result.stderr.strip() or 'Could not save attempt')
        n += 1
    result = git('push', '--porcelain', '--force-with-lease=refs/heads/' + branch + ':' + sha, 'origin', ':refs/heads/' + branch, check=False)
    if result.returncode:
        raise Unavailable('Saved ' + attempt + ', but the claim changed; it was not deleted.')
    git('switch', '--quiet', '--detach', 'origin/main')
    git('branch', '--quiet', '-D', branch)
    print('Saved ' + attempt + ' and released ' + branch)


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Broken as error:
        print(error, file=sys.stderr)
        sys.exit(2)
    except (Unavailable, OSError, UnicodeError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
