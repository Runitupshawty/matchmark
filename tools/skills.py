#!/usr/bin/env python3
"""Check repository skills and generate Claude's forwarding files."""
from pathlib import Path
import os
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
NAME = re.compile(r'[a-z0-9]+(?:-[a-z0-9]+)*\Z')
LINK = re.compile(r'\]\(([^)]+)\)')


def frontmatter(file):
    lines = file.read_text(encoding='utf-8').splitlines()
    if not lines or lines[0] != '---' or '---' not in lines[1:]:
        raise ValueError('missing front matter')
    end = lines.index('---', 1)
    fields = {}
    for line in lines[1:end]:
        match = re.fullmatch(r'(name|description):\s+(.+)', line)
        if not match or match[1] in fields:
            raise ValueError('unsupported front matter')
        key, value = match.groups()
        if value[0] in "\"'":
            if len(value) < 2 or value[-1] != value[0] or value[0] in value[1:-1]:
                raise ValueError('unsupported quoted value')
            value = value[1:-1]
        elif (value[0] in '[{|>!&*#@`' or value.startswith('- ') or
              re.search(r'\s#|:\s', value) or
              re.fullmatch(r'(?i:null|true|false|~|[-+]?[0-9][0-9_.]*)', value)):
            raise ValueError('unsupported value')
        fields[key] = value
    if set(fields) != {'name', 'description'}:
        raise ValueError('name and description are required')
    if not NAME.fullmatch(fields['name']) or len(fields['name']) > 64:
        raise ValueError('invalid name')
    if not fields['description'].strip() or len(fields['description']) > 1024:
        raise ValueError('invalid description')
    if len(lines) > 120:
        raise ValueError('more than 120 lines')
    return fields


def real_skills(root):
    return sorted(p for p in root.rglob('SKILL.md') if p.parent.parent.name == 'skills'
                  and p.parent.parent.parent.name == '.agents' and '.git' not in p.parts
                  and '.lake' not in p.parts)


def forwarder(root, file, fields):
    target = file.parent.parent.parent.parent / '.claude' / 'skills' / file.parent.name / 'SKILL.md'
    link = os.path.relpath(file, target.parent).replace(os.sep, '/')
    description = "'" + fields['description'].replace("'", "''") + "'"
    return target, f"---\nname: {fields['name']}\ndescription: {description}\n---\n\nRead [{fields['name']}]({link}) and follow it.\n"


def check(root, write=False):
    problems, expected, names, files = [], {}, {}, real_skills(root)
    for file in files:
        relative = file.relative_to(root)
        try:
            fields = frontmatter(file)
            if fields['name'] != file.parent.name:
                raise ValueError('name differs from folder')
            if fields['name'] in names:
                problems.append(f'{relative}: duplicate name {fields["name"]}')
            names[fields['name']] = file
            target, text = forwarder(root, file, fields)
            expected[target] = text
            if write:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text, encoding='utf-8')
            elif not target.is_file() or target.read_text(encoding='utf-8') != text:
                problems.append(f'{target.relative_to(root)}: missing or out of date')
        except (ValueError, UnicodeError) as error:
            problems.append(f'{relative}: {error}')
    for file in root.rglob('SKILL.md'):
        if file.parent.parent.name == 'skills' and file.parent.parent.parent.name == '.claude' and file not in expected:
            problems.append(f'{file.relative_to(root)}: no matching skill')
    agents = root / 'AGENTS.md'
    text = agents.read_text(encoding='utf-8') if agents.is_file() else ''
    match = re.search(r'^## Skills\s*$([\s\S]*?)(?=^## |\Z)', text, re.M)
    lines = match[1].splitlines() if match else []
    positions = [i for i, line in enumerate(lines) if line.startswith('|')]
    rows = []
    if positions:
        start = positions[0]
        end = start
        while end < len(lines) and lines[end].startswith('|'):
            rows.append(lines[end])
            end += 1
        if any(i >= end for i in positions):
            problems.append('AGENTS.md: a row stands outside the skills table')
    for row in rows[2:]:
        if len(LINK.findall(row)) != 1:
            problems.append('AGENTS.md: each skills table row must have one link')
    links = LINK.findall('\n'.join(rows[2:]))
    targets = [(root / link).resolve() for link in links]
    for file in files:
        count = targets.count(file.resolve())
        if count != 1:
            problems.append(f'{file.relative_to(root)}: listed {count} times in AGENTS.md skills table')
    for link, target in zip(links, targets):
        if target not in [file.resolve() for file in files]:
            problems.append(f'AGENTS.md: unexpected skill link {link}')
    return problems


def main():
    if sys.argv[1:] not in ([], ['write']):
        print('usage: skills.py [write]', file=sys.stderr)
        return 2
    problems = check(ROOT, write=bool(sys.argv[1:]))
    for problem in problems:
        print(problem, file=sys.stderr)
    print(f'{len(real_skills(ROOT))} skills, {len(problems)} problems')
    return bool(problems)


if __name__ == '__main__':
    sys.exit(main())
