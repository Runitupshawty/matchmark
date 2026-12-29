#!/usr/bin/env python3
"""Runs Matchmark on the pairs of code in examples/ and compares its answers with the known ones.

  check     fails if an answer is wrong or differs from the recorded one
  record    writes down the answers, unless one of them is wrong
  rebuild   builds the machine code from the sources again (needs riscv64-elf-gcc, -ld and -objcopy)
"""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

import time_limit

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / 'examples'
VERDICTS = ('equivalent', 'different')
ANSWERS = VERDICTS + ('unknown',)  # in the order of their exit codes

INTRODUCTION = '''# Examples

Pairs of small programs for which the right answer is known. **Truth** is that answer, and
`expected.json` in each folder says how it was found out. **Answer** is what Matchmark answers.
`tools/examples.py record` writes it to that file and to this table.

`python3 examples/evidence.py` finds the truth again with the SMT solver Z3 (needs the Python
package `z3-solver`), and `python3 examples/exhaustive.py` tries all 2^32 inputs for the programs
that have only one, and all buffers of `crc32-table` (needs a C compiler). For code with calls, `evidence.py` runs both
sides with a few inputs and answers of the called functions until they differ. `python3 tools/examples.py rebuild` builds
the machine code from the sources again (needs riscv64-elf-gcc, -ld and -objcopy, and arm-none-eabi-as and -objcopy).

RV32I is 32-bit RISC-V without extensions. RV32IC also has the 16-bit instructions (the C extension), and RV32IM the
ones that multiply and divide (the M extension). Armv6-M is the instruction set of the Cortex-M0 and M0+.

Some examples use instructions that the model does not cover. Their truth is what a real processor does.

| Example | Processor | Truth | Answer | What it is |
|---|---|---|---|---|
'''


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def write(path, text):
    path.write_bytes(text.encode('utf-8'))


def examples():
    return sorted(path.parent for path in EXAMPLES.glob('*/claim.json'))


def table():
    rows = []
    for path in examples():
        expected = read(path / 'expected.json')
        processor = read(path / 'claim.json')['processor']
        processor = {'armv6-m': 'Armv6-M'}.get(processor, processor.upper())
        rows.append(f'| [{path.name}]({path.name}/) | {processor} | {expected["truth"]} | {expected["answer"]} | '
                    f'{expected["description"]} |\n')
    return INTRODUCTION + ''.join(rows)


def ask(path, command, limit):
    """Matchmark's answer for one example and an empty text, or `None` and what went wrong.

    `seconds` in expected.json takes the place of the number behind `--seconds` in the command."""
    seconds = read(path / 'expected.json').get('seconds')
    if seconds is not None and '--seconds' in command:
        at = command.index('--seconds') + 1
        command = [*command[:at], str(seconds), *command[at + 1:]]
    try:
        result = time_limit.run([*command, str(path / 'claim.json')], limit)
    except subprocess.TimeoutExpired:
        return None, f'no answer after {limit} seconds'
    except OSError as error:
        return None, str(error)
    word = result.stdout.partition('\n')[0]
    if word in ANSWERS and result.returncode == ANSWERS.index(word):
        return word, ''
    return None, f'exit code {result.returncode}: {(result.stdout + result.stderr).strip()}'


def compare(command, limit, jobs, record):
    paths = examples()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        answers = list(pool.map(lambda path: ask(path, command, limit), paths))
    failed, changed = [], []
    settled = 0
    for path, (answer, error) in zip(paths, answers):
        expected = read(path / 'expected.json')
        if error:
            failed.append(f'{path.name}: {error}')
        elif answer in VERDICTS and answer != expected['truth']:
            failed.append(f'{path.name}: WRONG VERDICT {answer}, the truth is {expected["truth"]}')
        elif answer != expected['answer']:
            changed.append(f'{path.name}: {answer}, the recorded answer is {expected["answer"]}')
        settled += answer in VERDICTS
    print(f'{len(paths)} examples, {settled} settled, {len(failed)} failed, {len(changed)} changed')
    for line in failed + changed:
        print('  ' + line)
    if failed or not paths:
        return 1
    if record:
        for path, (answer, _) in zip(paths, answers):
            expected = {**read(path / 'expected.json'), 'answer': answer}
            write(path / 'expected.json', json.dumps(expected, indent=2) + '\n')
        write(EXAMPLES / 'README.md', table())
        return 0
    if (EXAMPLES / 'README.md').read_text(encoding='utf-8') != table():
        print('  examples/README.md is out of date')
        changed.append('README.md')
    if changed:
        print('If this is right, run: python3 tools/examples.py record')
    return 1 if changed else 0


def split(data, processor):
    """The instructions in this machine code, as the claim file writes them."""
    code, at = [], 0
    while at < len(data):
        # the lowest two bits of a RISC-V instruction say how long it is
        width = 4 if processor != 'armv6-m' and data[at] & 3 == 3 else 2
        if at + width > len(data):
            raise ValueError('incomplete instruction in assembled code')
        code.append(data[at:at + width][::-1].hex())
        at += width
    return code


def build(folder, side, processor, at=None, symbols=()):
    """The machine code of one side, as the claim file writes it.

    With `at`, the code is linked to begin at that address, and each of `symbols`, a name and an address, is a
    function there.
    """
    with tempfile.TemporaryDirectory() as work:
        compiled, code = Path(work) / 'code.o', Path(work) / 'code.bin'
        if processor == 'armv6-m':
            assembler = ['arm-none-eabi-as', '-mcpu=cortex-m0', '-mthumb', *side.get('flags', [])]
            objcopy = 'arm-none-eabi-objcopy'
        elif processor in ('rv32i', 'rv32im', 'rv32ic', 'rv32imc'):
            assembler = ['riscv64-elf-gcc', f'-march={processor}', '-mabi=ilp32', *side.get('flags', []), '-c']
            objcopy = 'riscv64-elf-objcopy'
        else:
            raise ValueError(f'unsupported processor: {processor}')
        subprocess.run([*assembler, str(folder / side['source']), '-o', str(compiled)], check=True)
        if at is not None:
            linked = Path(work) / 'code.elf'
            subprocess.run(['riscv64-elf-ld', '-m', 'elf32lriscv', f'-Ttext={at}', '-e', '0',
                            *[f'--defsym={name}={address}' for name, address in symbols],
                            str(compiled), '-o', str(linked)], check=True)
            compiled = linked
        subprocess.run([objcopy, '-O', 'binary', '-j', '.text', str(compiled), str(code)], check=True)
        return split(code.read_bytes(), processor)


def rebuild():
    differing = 0
    for path in examples():
        claim, sides = read(path / 'claim.json'), read(path / 'build.json')
        for side in ('left', 'right'):
            if claim['format'] == 3:  # one piece, linked to its address, which calls the named functions
                [piece] = claim[side]
                symbols = [(call['name'], call[side]) for call in claim['calls']]
                code = [{'at': piece['at'], 'code': build(path, sides[side], claim['processor'], piece['at'], symbols)}]
            else:
                code = build(path, sides[side], claim['processor'])
            if code != claim[side]:
                print(f'{path.name}, {side}: the claim has {claim[side]}, the source gives {code}')
                differing += 1
    print(f'{len(examples())} examples built, {differing} programs differ')
    return 1 if differing else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('action', choices=['check', 'record', 'rebuild'])
    parser.add_argument('--command', default=f'{shlex.quote(str(ROOT / ".lake/build/bin/matchmark"))} '
                        'compare --fresh --seconds 120', help='what to run, the claim file is added at the end')
    parser.add_argument('--limit', type=float, default=600, help='seconds until an answer is given up')
    parser.add_argument('--jobs', type=int, default=max(2, (os.cpu_count() or 1) // 2),
                        help='how many examples run at the same time')
    args = parser.parse_args()
    if args.action == 'rebuild':
        return rebuild()
    return compare(shlex.split(args.command), args.limit, args.jobs, args.action == 'record')


if __name__ == '__main__':
    sys.exit(main())
