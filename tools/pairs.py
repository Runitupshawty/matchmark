#!/usr/bin/env python3
"""Build and measure compiler-generated arithmetic pairs."""
import argparse
import concurrent.futures
import itertools
import json
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / 'benchmarks/arithmetic'
DATA = DIR / 'pairs.json'
OPTIONS = ['-O1', '-O2', '-O3', '-Os']
ALLOWED = {'add', 'addi', 'sub', 'and', 'andi', 'or', 'ori', 'xor', 'xori',
           'sll', 'slli', 'srl', 'srli', 'sra', 'srai', 'slt', 'slti',
           'sltu', 'sltiu', 'lui'}


def instructions(disassembly, name):
    """Read one section and reject relocations and instructions outside the model."""
    if re.search(r'^\s*[0-9a-f]+:\s+R_', disassembly, re.M):
        raise ValueError(f'{name}: relocation in function')
    words = []
    for line in disassembly.splitlines():
        match = re.match(r'^\s*[0-9a-f]+:\s+([0-9a-f]+)\s+(\S+)\s*(.*)', line)
        if not match:
            continue
        word, op, operands = match.groups()
        if len(word) != 8:
            raise ValueError(f'{name}: unsupported instruction {word} {op} {operands}')
        if words and words[-1] == '00008067':
            raise ValueError(f'{name}: instruction after return: {op} {operands}')
        if op not in ALLOWED and not (op == 'jalr' and operands.replace(' ', '') in
                                       ('zero,0(ra)', 'zero,ra,0')):
            raise ValueError(f'{name}: unsupported instruction {op} {operands}')
        words.append(word)
    if not words or words[-1] != '00008067':
        raise ValueError(f'{name}: missing return')
    return words


def build():
    source = DIR / 'functions.c'
    names = re.findall(r'^u32 (\w+)\(', source.read_text(), re.M)
    compiler = subprocess.check_output(['riscv64-elf-gcc', '--version'], text=True).splitlines()[0]
    variants = {name: {} for name in names}
    with tempfile.TemporaryDirectory() as tmp:
        for option in OPTIONS:
            obj = Path(tmp) / 'code.o'
            flags = ['-march=rv32i', '-mabi=ilp32', '-ffreestanding', '-ffunction-sections', option]
            subprocess.run(['riscv64-elf-gcc', *flags, '-c', str(source), '-o', str(obj)], check=True)
            for name in names:
                listing = subprocess.check_output(['riscv64-elf-objdump', '-dr', '-M', 'no-aliases',
                                                   '-j', '.text.' + name, str(obj)], text=True)
                variants[name][option] = instructions(listing, name)
    pairs = []
    for name, versions in variants.items():
        made = 0
        for left, right in itertools.combinations(OPTIONS, 2):
            if versions[left] != versions[right]:
                pairs.append({'name': f'{name}-{left[1:]}-{right[1:]}', 'function': name,
                              'left': versions[left], 'right': versions[right],
                              'mayDiffer': ['a1-a7', 't0-t6'], 'compiler': compiler,
                              'options': {'common': flags[:-1], 'left': left, 'right': right}})
                made += 1
                if made == 1:
                    break
        if made != 1:
            raise ValueError(f'{name}: no distinct pair')
    DATA.write_text(json.dumps(pairs, indent=2) + '\n')
    print(f'{len(pairs)} pairs from {len(names)} functions')


def ask(pair, command, limit):
    claim = {k: pair[k] for k in ('left', 'right', 'mayDiffer')}
    claim.update(format=1, processor='rv32i')
    start = time.monotonic()
    reason = ''
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'claim.json'
        path.write_text(json.dumps(claim))
        try:
            process = subprocess.Popen([*command, str(path)], stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE, text=True,
                                       start_new_session=(os.name == 'posix'))
            try:
                stdout, stderr = process.communicate(timeout=limit)
            except subprocess.TimeoutExpired:
                if os.name == 'posix':
                    os.killpg(process.pid, signal.SIGKILL)
                else:
                    process.kill()
                process.communicate()
                raise
            answer = stdout.splitlines()[0] if stdout else ''
            if answer not in ('equivalent', 'different', 'unknown') or process.returncode != ('equivalent', 'different', 'unknown').index(answer):
                answer = 'error'
                reason = f'exit {process.returncode}: {stdout.strip()} {stderr.strip()}'
            elif answer == 'unknown':
                reason = ' '.join(stdout.splitlines()[1:]).strip()
        except subprocess.TimeoutExpired:
            answer, reason = 'timeout', f'no answer after {limit} seconds'
        except OSError as error:
            answer, reason = 'error', str(error)
    return pair['name'], answer, time.monotonic() - start, reason


def run(args):
    pairs = json.loads(DATA.read_text())
    if args.only:
        pairs = [p for p in pairs if p['name'] == args.only]
        if not pairs:
            raise ValueError(f'no pair named {args.only}')
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        answers = list(pool.map(lambda p: ask(p, shlex.split(args.command), args.limit), pairs))
    settled = sum(a in ('equivalent', 'different') for _, a, _, _ in answers)
    within = sum(a in ('equivalent', 'different') and seconds <= 120
                 for _, a, seconds, _ in answers)
    table = f'# Arithmetic benchmark\n\n{settled} of {len(answers)} pairs settled; {within} within 120 seconds.\n\n| Pair | Verdict | Seconds | Reason |\n|---|---|---:|---|\n'
    table += ''.join(f'| {n} | {a} | {s:.2f} | {reason.replace(chr(124), chr(92) + chr(124))} |\n' for n, a, s, reason in answers)
    Path(args.output).write_text(table)
    print(f'{settled} of {len(answers)} settled; table: {args.output}')
    return int(any(a in ('error', 'timeout') for _, a, _, _ in answers))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['build', 'run'])
    parser.add_argument('--only')
    parser.add_argument('--jobs', type=int, default=4, choices=range(1, 5))
    parser.add_argument('--limit', type=float, default=150)
    parser.add_argument('--command', default=f'{shlex.quote(str(ROOT / ".lake/build/bin/matchmark"))} compare --seconds 120')
    parser.add_argument('--output', default=str(DIR / 'results.md'))
    args = parser.parse_args()
    try:
        return build() if args.action == 'build' else run(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    raise SystemExit(main())
