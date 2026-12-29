#!/usr/bin/env python3
"""Compares the claim files of a project in a GitHub run. action.yml in the root calls it.

  settings             writes `version` and `key` for the steps that follow
  compare PROGRAM      compares every claim, writes the summary, and fails if an answer is not the expected one

The environment gives the inputs of the action: CLAIMS, SECONDS_EACH and VERSION. CLAIMS has one file on a
line, and after a colon the answers that the project accepts, `equivalent` if there are none:

  claims/parse.json
  claims/old-bug.json: different
  claims/checksum.json: equivalent or unknown

It takes nothing from the project but these files, and runs with `python3 -I`, away from the project's folder.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
EXIT_CODES = {'equivalent': 0, 'different': 1, 'unknown': 2, 'error': 3}
# GitHub shows no summary at all if a step writes more than 1 MiB
SUMMARY_LIMIT = 1000 * 1024


def expectations(text):
    """The claim files of the input `claims`, each with the answers that the project accepts."""
    found = []
    for line in filter(None, map(str.strip, text.splitlines())):
        path, colon, answers = line.rpartition(':')
        accepted = answers.split(' or ') if colon else ['equivalent']
        accepted = [answer.strip() for answer in accepted]
        path = path.strip() if colon else line
        for answer in accepted:
            if answer not in ('equivalent', 'different', 'unknown'):
                raise SystemExit(f"claims: '{line}' asks for '{answer}'; "
                                 'the answers are equivalent, different and unknown')
        if not path:
            raise SystemExit(f"claims: '{line}' names no file")
        if path in (other for other, _ in found):
            raise SystemExit(f"claims: '{path}' is there twice")
        found.append((path, accepted))
    if not found:
        raise SystemExit('claims: there is no claim file to compare')
    return found


def seconds(text):
    if not re.fullmatch('[1-9][0-9]*', text):
        raise SystemExit(f"seconds: '{text}' is not a whole number above 0")
    return text


def version(asked):
    """The release to install: the one that was asked for, or the one that this action belongs to."""
    if not asked:
        asked = re.search(r'^version = "(.+)"$', (ROOT / 'lakefile.toml').read_text(encoding='utf-8'), re.M).group(1)
    if not re.fullmatch(r'v?[0-9][0-9A-Za-z.+-]*', asked):
        raise SystemExit(f"version: '{asked}' is not a version such as 0.2.0")
    return asked.removeprefix('v')


def key(claims, project, *settings):
    """A name for the kept proofs that changes when a claim does, or something that decides what is proved."""
    whole = hashlib.sha256()
    for part in [*map(str.encode, settings), *(content(project / path) for path, _ in claims)]:
        whole.update(hashlib.sha256(part).digest())
    return whole.hexdigest()


def content(path):
    try:
        return path.read_bytes()
    except OSError:
        return b''  # `compare` says what is wrong with the file


def ask(program, path, limit):
    """The answer, and the Markdown under it. An answer only counts if text and exit code agree."""
    done = subprocess.run([str(program), 'compare', str(path), '--seconds', limit, '--markdown'],
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, encoding='utf-8', errors='replace')
    first, _, rest = done.stdout.partition('\n')
    answer = first.removeprefix('## Matchmark: ')
    if first == answer or EXIT_CODES.get(answer) != done.returncode:
        return 'error', f'Matchmark ended with exit code {done.returncode} and without an answer.'
    return answer, rest.strip()


def code(text):
    """Text as code in a table of Markdown."""
    return f'<code>{escaped(text)}</code>'


def escaped(text):
    for sign in '&<>|`*_[]\\':
        text = text.replace(sign, f'&#{ord(sign)};')
    return text


def command(kind, text):
    """A line that GitHub shows on the page of the run."""
    text = text.replace('%', '%25').replace('\r', '%0D').replace('\n', '%0A')
    print(f'::{kind}::{text}', flush=True)


def summary(results, limit=SUMMARY_LIMIT):
    """Every answer in one table, and below it what Matchmark says about each claim, as far as there is room."""
    wrong = sum(answer not in accepted for _, accepted, answer, _ in results)
    lines = ['## Matchmark', '',
             f'{wrong} of {len(results)} answers are not the expected ones.' if wrong else
             'Every answer is an expected one.', '',
             '| | Claim | Answer | Expected |', '| --- | --- | --- | --- |']
    for path, accepted, answer, _ in results:
        sign = '✅' if answer in accepted else '❌'
        lines.append(f'| {sign} | {code(path)} | {answer} | {" or ".join(accepted)} |')
    text = '\n'.join(lines) + '\n'
    # the claims that need a look come first, so that they are there if the room is not enough for all
    for path, accepted, answer, details in sorted(results, key=lambda result: result[2] in result[1]):
        part = f'\n<details><summary>{code(path)}: {answer}</summary>\n\n{details}\n\n</details>\n'
        if len((text + part).encode()) > limit - 200:
            part = f'\n{code(path)}: the details are too long for this page.\n'
            if len((text + part).encode()) > limit - 200:
                return text + '\nThere is no room for the details of the other claims.\n'
        text += part
    return text


def compare(program, claims, project, limit):
    results = []
    for path, accepted in claims:
        start = time.monotonic()
        answer, details = ask(program, project / path, limit)
        expected = ' or '.join(accepted)
        took = f'{time.monotonic() - start:.0f} s'
        if answer in accepted:
            print(f'{path}: {answer}, as expected, {took}', flush=True)
        else:
            command('error', f'{path}: the answer is {answer}, expected was {expected}')
        results.append((path, accepted, answer, details))
    return results


def write(setting, text):
    """Adds to one of the files that GitHub reads after a step."""
    if os.environ.get(setting):
        with open(os.environ[setting], 'a', encoding='utf-8') as file:
            file.write(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    subs = parser.add_subparsers(dest='action', required=True)
    subs.add_parser('settings')
    subs.add_parser('compare').add_argument('program', type=Path)
    args = parser.parse_args()
    claims = expectations(os.environ.get('CLAIMS', ''))
    limit = seconds(os.environ.get('SECONDS_EACH', '').strip())
    project = Path(os.environ['GITHUB_WORKSPACE'])
    if args.action == 'settings':
        release = version(os.environ.get('VERSION', '').strip())
        write('GITHUB_OUTPUT', f'version={release}\nkey={key(claims, project, release, limit)}\n')
        return 0
    results = compare(args.program, claims, project, limit)
    write('GITHUB_STEP_SUMMARY', summary(results))
    write('GITHUB_OUTPUT', 'finished=true\n')
    return int(any(answer not in accepted for _, accepted, answer, _ in results))


if __name__ == '__main__':
    sys.exit(main())
