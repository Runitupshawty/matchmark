#!/usr/bin/env python3
"""Checks that the links in Markdown files to other files of the repository lead somewhere."""
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent.parent

FENCED = re.compile(r'^ *(```|~~~).*?^ *\1', re.M | re.S)
LINK = re.compile(r'\]\(([^)\s]+)\)')
HEADING = re.compile(r'^#+ +(.+?) *$', re.M)


def anchors(text):
    """The names that GitHub gives to the headings of a file."""
    names = []
    for heading in HEADING.findall(FENCED.sub('', text)):
        name = re.sub(r'[^\w\- ]', '', heading.lower()).replace(' ', '-')
        same = sum(1 for other in names if re.fullmatch(re.escape(name) + r'(-\d+)?', other))
        names.append(f'{name}-{same}' if same else name)
    return names


def broken(root, files):
    """The links that lead nowhere, each with the file it is in."""
    found = []
    for file in files:
        text = (root / file).read_text(encoding='utf-8')
        for link in LINK.findall(FENCED.sub('', text)):
            if re.match(r'[a-z]+:', link):
                continue
            path, _, anchor = unquote(link).partition('#')
            target = (root / file).parent / path if path else root / file
            if not target.exists():
                found.append(f'{file}: there is no {link}')
            elif anchor and anchor not in anchors(target.read_text(encoding='utf-8')):
                found.append(f'{file}: there is no heading for {link}')
    return found


def main():
    listed = subprocess.run(['git', 'ls-files', '--cached', '--others', '--exclude-standard', '*.md'],
                            cwd=ROOT, stdout=subprocess.PIPE, encoding='utf-8', check=True).stdout
    files = [file for file in listed.splitlines() if (ROOT / file).exists()]
    found = broken(ROOT, files)
    for problem in found:
        print(problem, file=sys.stderr)
    print(f'{len(files)} files, {len(found)} broken links')
    return 1 if found or not files else 0


if __name__ == '__main__':
    sys.exit(main())
