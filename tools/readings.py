#!/usr/bin/env python3
"""Has somebody read the changes to the files that verdicts rest on?

    python3 tools/readings.py [COMMIT]       look for a reading of each of these files that is not as
                                             it was on `main`; COMMIT is what to look at, if it is not
                                             what lies in this folder
    python3 tools/readings.py files          list the files that this is about
    python3 tools/readings.py add WHO WHAT [FILE...]
                                             write down that WHO read the changed files, or these, and
                                             WHAT they checked; for a reader who did not write them
"""
import datetime
import os
import re
import subprocess
import sys
import textwrap
from pathlib import Path

FOLDER = 'docs/readings'
FILES = ['Main.lean', 'Matchmark/Certificate.lean', 'Matchmark/Cli.lean', 'Matchmark/Trusted',
         'lean-toolchain', 'tools/audit.lean', 'tools/readings.py']
SHORT = 12
READ = re.compile(rf'^- `([0-9a-f]{{{SHORT}}})` `(.+)`$', re.M)


class Unavailable(Exception):
    pass


def git(*args, input=None):
    done = subprocess.run(['git', *args], input=input, capture_output=True, encoding='utf-8')
    if done.returncode:
        raise Unavailable(done.stderr.strip())
    return done.stdout


def versions(commit=None):
    """These files, each with the name that Git gives to its content."""
    if commit:
        lines = git('ls-tree', '-r', '-z', commit, '--', *FILES).split('\0')[:-1]
        return {name: about.split()[2][:SHORT] for about, name in (line.split('\t') for line in lines)}
    names = git('ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', *FILES).split('\0')
    names = [name for name in names if Path(name).is_file()]
    found = git('hash-object', '--stdin-paths', input='\n'.join(names)).split()
    return {name: version[:SHORT] for name, version in zip(names, found)}


def readings(commit=None):
    """What has been read: files with the version that was read."""
    if commit:
        names = git('ls-tree', '--name-only', commit, '--', FOLDER + '/').splitlines()
        pages = [git('show', f'{commit}:{name}') for name in names if name.endswith('.md')]
    else:
        pages = [path.read_text(encoding='utf-8') for path in Path(FOLDER).glob('*.md')]
    return {(name, version) for page in pages for version, name in READ.findall(page)}


def unread(commit=None):
    """The files that somebody changed since `main` and nobody has read in this version."""
    start = git('merge-base', 'origin/main', commit or 'HEAD').strip()
    before, read = versions(start), readings(commit)
    return [name for name, version in versions(commit).items()
            if before.get(name) != version and (name, version) not in read]


def add(who, what, names):
    present = versions()
    names = names or unread()
    if not names:
        raise Unavailable('No change here waits for a reader.')
    for name in names:
        if name not in present:
            raise Unavailable(f'{name} is not one of the files that verdicts rest on.')
    topic = re.sub(r'^(task|read)/', '', git('branch', '--show-current').strip()).replace('/', '-')
    today = datetime.date.today().isoformat()
    path, number = Path(FOLDER) / f'{today}-{topic or "reading"}.md', 1
    while path.exists():
        number += 1
        path = path.with_name(f'{today}-{topic or "reading"}-{number}.md')
    path.parent.mkdir(parents=True, exist_ok=True)
    text = '\n\n'.join(textwrap.fill(' '.join(part.split()), 100, break_on_hyphens=False)
                       for part in re.split(r'\n\s*\n', what))
    listed = '\n'.join(f'- `{present[name]}` `{name}`' for name in names)
    path.write_text(f'# {topic or "Reading"}\n\nRead on {today} by {who}:\n\n{listed}\n\n{text}\n',
                    encoding='utf-8', newline='\n')
    print(f'Wrote {path.as_posix()}. Commit and push it.')


def main(args):
    os.chdir(git('rev-parse', '--show-toplevel').strip())
    if args == ['files']:
        print('\n'.join(versions()))
    elif len(args) >= 3 and args[0] == 'add' and args[1].strip() and args[2].strip():
        add(args[1].strip(), args[2].strip(), args[3:])
    elif len(args) > 1 or args and (args[0] == 'add' or args[0].startswith('-')):
        raise Unavailable(__doc__)
    elif waiting := unread(*args):
        raise Unavailable('Verdicts rest on these files, and nobody has read them as they are now:\n  '
                          + '\n  '.join(waiting) + '\nSomebody who did not write the changes has to '
                          'read them first. See "Reading trusted code" in AGENTS.md.')
    else:
        print('No change to the files that verdicts rest on waits for a reader.')


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except Unavailable as error:
        raise SystemExit(str(error))
