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


def calls(claim):
    """Whether one side of a RISC-V claim has a call: `jal` or `jalr` that keeps the place to return to."""
    words = [int(word, 16) for side in ('left', 'right') for word in claim[side]]
    return any(word & 0x7f in (0x6f, 0x67) and word >> 7 & 31 for word in words)


def count(report, read):
    """The lines about a report. `read` gives the claim in a file."""
    rows = report['functions']
    unknown = [row for row in rows if row.get('answer') == 'unknown']
    with_calls = [row for row in unknown if calls(read(row['claim']))]
    tables = [
        ('categories', Counter(row['category'] for row in rows)),
        ('answers', Counter(row['answer'] for row in rows if 'answer' in row)),
        ('unknown, by the reason', Counter(group(row['details'][0]) for row in unknown)),
        ('unknown with a call in the code, by the reason', Counter(group(row['details'][0]) for row in with_calls)),
        ('same words but not covered, by the reason',
         Counter(group(row['reason']) for row in rows if row['category'] == 'same words but not covered')),
    ]
    lines = [f'functions: {len(rows)}', f'exit code: {report["exitCode"]}']
    for title, counts in tables:
        lines += ['', f'{title}: {sum(counts.values())}']
        lines += [f'{number:6}  {name}' for name, number in sorted(counts.items(), key=lambda item: (-item[1], item[0]))]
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
