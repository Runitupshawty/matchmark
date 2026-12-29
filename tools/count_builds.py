#!/usr/bin/env python3
"""Count what `matchmark builds --json` says: the categories, the answers, and why answers are `unknown`.

Run it in the folder where `matchmark builds` ran, so that the paths of the claim files lead to them:

    python3 count_builds.py answers.json
"""
import json
import re
import sys
from collections import Counter
from pathlib import Path


def group(reason):
    """A reason without the numbers that differ from one function to the next."""
    reason = re.sub(r'instruction \d+( of the (left|right) code)?, [0-9a-f]+', 'an instruction', reason)
    return re.sub(r'\d+', 'N', reason)


def instruction(word):
    """What kind of RV32 instruction a word is, as far as these counts tell them apart."""
    opcode, keeps, base = word & 0x7f, word >> 7 & 31, word >> 15 & 31
    if opcode in (0x6f, 0x67) and keeps:
        return 'a call'  # `jal` or `jalr` that keeps the place to return to
    if opcode == 0x67 and word != 0x00008067:
        return 'a jump through a register, not a return'
    if opcode in (0x03, 0x23):
        return 'a load or store through sp' if base == 2 else 'a load or store through another register'
    if opcode in (0x63, 0x6f) and word >> 31:
        return 'a branch or jump back'
    return {0x73: 'a system instruction', 0x0f: 'a fence', 0x2f: 'an atomic instruction'}.get(opcode)


def leaves(word, index, length):
    """Whether this word, at this place in code of this length, is a jump to a place outside of the code."""
    if word & 0x7f != 0x6f or word >> 7 & 31:
        return False
    offset = (word >> 21 & 0x3ff) << 1 | (word >> 20 & 1) << 11 | (word >> 12 & 0xff) << 12 | (word >> 31) << 20
    offset -= (word >> 31) << 21
    return not 0 <= 4 * index + offset < 4 * length


def has(claim):
    """The kinds of instructions that stand in one side or the other of a claim, for code with 32-bit instructions."""
    found = set()
    for side in ('left', 'right'):
        for index, text in enumerate(claim[side]):
            word = int(text, 16)
            jumps_out = leaves(word, index, len(claim[side]))
            found.add('a jump out of the function' if jumps_out else instruction(word))
    return found - {None}


def outside_model(reason):
    """The kind of the instruction that a reason names, if it is one that the model leaves out."""
    word = re.search(r'instruction \d+, ([0-9a-f]{8})$', reason)
    return word and instruction(int(word[1], 16))


def count(report, read):
    """The lines about a report. `read` gives the claim in a file."""
    rows = report['functions']
    unknown = [row for row in rows if row.get('answer') == 'unknown']
    found = [has(read(row['claim'])) for row in unknown]
    tables = [
        ('categories', Counter(row['category'] for row in rows)),
        ('answers', Counter(row['answer'] for row in rows if 'answer' in row)),
        ('unknown, by the reason', Counter(group(row['details'][0]) for row in unknown)),
        ('same words but not covered, by the reason',
         Counter(outside_model(row['reason']) or group(row['reason'])
                 for row in rows if row['category'] == 'same words but not covered')),
    ]
    lines = [f'functions: {len(rows)}', f'exit code: {report["exitCode"]}']
    for title, counts in tables:
        lines += ['', f'{title}: {sum(counts.values())}']
        lines += [f'{number:6}  {name}' for name, number in sorted(counts.items(), key=lambda item: (-item[1], item[0]))]
    # one function can be in several of these
    lines += ['', f'unknown, by what the code has: {len(unknown)}']
    lines += [f'{number:6}  {name}' for name, number in
              sorted(Counter(kind for kinds in found for kind in kinds).items(), key=lambda item: (-item[1], item[0]))]
    stack = sum(kinds - {'a branch or jump back'} == {'a load or store through sp'} for kinds in found)
    lines += [f'{stack:6}  of these loads and stores only through sp, and no call, system, fence or atomic instruction']
    lines += ['', 'different:'] + [f'  {row["name"]}' for row in rows if row.get('answer') == 'different']
    data = report['data']
    lines += ['', 'data differs: ' + ', '.join(data['differing']) if 'differing' in data
              else 'data not compared: ' + data['notCompared']]
    return lines + report['outside']


def main():
    if len(sys.argv) != 2:
        sys.exit('usage: count_builds.py ANSWERS.json')
    report = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
    print('\n'.join(count(report, lambda path: json.loads(Path(path).read_text(encoding='utf-8')))))


if __name__ == '__main__':
    main()
