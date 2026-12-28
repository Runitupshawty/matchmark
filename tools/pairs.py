#!/usr/bin/env python3
"""Build and measure compiler-generated arithmetic pairs."""
import argparse
from collections import Counter
import concurrent.futures
import itertools
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import time

import time_limit

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / 'benchmarks/arithmetic'
RESULTS = DIR / 'results.md'
OPTIONS = ['-O1', '-O2', '-O3', '-Os']
ALLOWED = {'add', 'addi', 'sub', 'and', 'andi', 'or', 'ori', 'xor', 'xori',
           'sll', 'slli', 'srl', 'srli', 'sra', 'srai', 'slt', 'slti',
           'sltu', 'sltiu', 'lui'}


def instructions(disassembly, name):
    """Read a function; relocations and control flow outside it are errors."""
    if re.search(r'^\s*[0-9a-f]+:\s+R_', disassembly, re.M):
        raise ValueError(f'{name}: relocation in function')
    lines = []
    for line in disassembly.splitlines():
        match = re.match(r'^\s*([0-9a-f]+):\s+([0-9a-f]+)\s+(\S+)\s*(.*)', line)
        if match:
            address, word, op, operands = match.groups()
            if len(word) != 8:
                raise ValueError(f'{name}: unsupported instruction {word} {op} {operands}')
            lines.append((int(address, 16), word, op, operands))
    addresses = {a for a, _, _, _ in lines}
    returns = 0
    for address, word, op, operands in lines:
        value = int(word, 16)
        if op in ('beq', 'bne', 'blt', 'bge', 'bltu', 'bgeu', 'jal'):
            if op == 'jal' and (value >> 7) & 31:
                raise ValueError(f'{name}: call {op} {operands}')
            if op == 'jal':
                offset = ((value >> 31) << 20 | ((value >> 12) & 255) << 12 |
                          ((value >> 20) & 1) << 11 | ((value >> 21) & 1023) << 1)
                offset = (offset ^ (1 << 20)) - (1 << 20)
            else:
                offset = ((value >> 31) << 12 | ((value >> 7) & 1) << 11 |
                          ((value >> 25) & 63) << 5 | ((value >> 8) & 15) << 1)
                offset = (offset ^ (1 << 12)) - (1 << 12)
            if address + offset not in addresses:
                raise ValueError(f'{name}: branch or jump outside function')
        elif word == '00008067':
            returns += 1
        elif op not in ALLOWED:
            raise ValueError(f'{name}: unsupported instruction {op} {operands}')
    if not returns:
        raise ValueError(f'{name}: missing return')
    return [word for _, word, _, _ in lines]


def signature(words):
    """A multiset with register fields and control-flow distances removed."""
    result = []
    for word in words:
        value = int(word, 16)
        opcode = value & 127
        if opcode == 0x63:  # branch: rs1, rs2 and immediate
            value &= 0x707f
        elif opcode == 0x6f:  # jump: rd and immediate
            value &= 0x7f
        elif opcode in (0x33,):
            value &= ~((31 << 7) | (31 << 15) | (31 << 20))
        elif opcode in (0x13, 0x67):
            value &= ~((31 << 7) | (31 << 15))
        elif opcode == 0x37:
            value &= ~(31 << 7)
        result.append(value)
    return Counter(result)


def sources(names):
    if names:
        paths = [DIR / (name + '.c') for name in names]
        if any(not p.is_file() or p.parent != DIR for p in paths):
            raise ValueError('unknown C file')
        return paths
    return sorted(DIR.glob('*.c'))


def functions(source):
    found = re.findall(r'^\s*(?:u32|i32|uint32_t|int32_t|unsigned int|int)\s+(\w+)\s*\(([^)]*)\)\s*\{', source.read_text(), re.M)
    if not found:
        raise ValueError(f'{source.name}: no functions found')
    groups = {}
    for name, args in found:
        base = name.split('__', 1)[0]
        arity = len(args.split(',')) if args.strip() and args.strip() != 'void' else 0
        if not 1 <= arity <= 3:
            raise ValueError(f'{name}: expected one to three arguments')
        groups.setdefault(base, []).append((name, arity))
    for base, ways in groups.items():
        if len({n for n, _ in ways}) != len(ways) or len({a for _, a in ways}) != 1:
            raise ValueError(f'{base}: duplicate names or inconsistent argument counts')
    return groups


def build(names=None):
    compiler = subprocess.check_output(['riscv64-elf-gcc', '--version'], text=True).splitlines()[0]
    flags = ['-march=rv32i', '-mabi=ilp32', '-ffreestanding', '-ffunction-sections', '-mno-relax']
    for source in sources(names):
        groups = functions(source)
        variants = {name: {} for ways in groups.values() for name, _ in ways}
        with tempfile.TemporaryDirectory() as tmp:
            for option in OPTIONS:
                obj = Path(tmp) / 'code.o'
                subprocess.run(['riscv64-elf-gcc', *flags, option, '-c', str(source), '-o', str(obj)], check=True)
                for name in variants:
                    listing = subprocess.check_output(['riscv64-elf-objdump', '-dr', '-M', 'no-aliases', '-j', '.text.' + name, str(obj)], text=True)
                    variants[name][option] = instructions(listing, name)
        pairs = []
        for base, ways in groups.items():
            candidates = list(itertools.combinations([n for n, _ in ways], 2)) if len(ways) > 1 else [(ways[0][0], ways[0][0])]
            for left, right in candidates:
                levels = list(itertools.product(['-O2', '-O1', '-O3', '-Os'], repeat=2)) if left != right else list(itertools.combinations(OPTIONS, 2))
                chosen = next(((l, r) for l, r in levels if (signature(variants[left][l]) != signature(variants[right][r]) if left != right else variants[left][l] != variants[right][r])), None)
                if chosen is None:
                    raise ValueError(f'{left} and {right}: no distinct pair')
                l, r = chosen
                name = f'{left}-vs-{right}' if left != right else f'{left}-{l[1:]}-{r[1:]}'
                pairs.append({'name': name, 'function': base, 'ways': [left, right], 'left': variants[left][l], 'right': variants[right][r], 'mayDiffer': ['a1-a7', 't0-t6'], 'compiler': compiler, 'options': {'common': flags, 'left': l, 'right': r}})
        source.with_suffix('.json').write_text(json.dumps(pairs, indent=2) + '\n')
        print(f'{source.stem}: {len(pairs)} pairs from {len(groups)} functions')


def try_sources(names=None):
    for source in sources(names):
        groups = functions(source)
        checks = []
        for ways in groups.values():
            if len(ways) < 2:
                continue
            for (left, arity), (right, _) in itertools.combinations(ways, 2):
                args = ', '.join(f'v[{i}]' for i in range(arity))
                checks.append(f'if ({left}({args}) != {right}({args})) {{ printf("{left} != {right}: %08x %08x %08x\\n", v[0], v[1], v[2]); return 1; }}')
        harness = r'''
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
#include "SOURCE"
int main(void) {
  uint32_t v[3], seed = 0x12345678u;
  const uint32_t edge[] = {0, 1, 2, 0x7fffffff, 0x80000000u, 0xfffffffeu, 0xffffffffu};
  for (unsigned i = 0; i < 343 + 1000000; ++i) {
    if (i < 343) { v[0] = edge[i / 49]; v[1] = edge[(i / 7) % 7]; v[2] = edge[i % 7]; }
    else for (int j = 0; j < 3; ++j) { seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5; v[j] = seed; }
    CHECKS
  }
  return 0;
}
'''.replace('SOURCE', str(source)).replace('CHECKS', '\n    '.join(checks))
        with tempfile.TemporaryDirectory() as tmp:
            cfile, exe = Path(tmp) / 'try.c', Path(tmp) / 'try'
            cfile.write_text(harness)
            subprocess.run(['cc', '-std=c11', '-O1', '-fsanitize=undefined', '-fno-sanitize-recover', str(cfile), '-o', str(exe)], check=True)
            subprocess.run([str(exe)], check=True)
        print(f'{source.stem}: ways agree on edge and random inputs')

def ask(pair, command, limit):
    claim = {k: pair[k] for k in ('left', 'right', 'mayDiffer')}
    claim.update(format=1, processor='rv32i')
    start = time.monotonic()
    reason = ''
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'claim.json'
        path.write_text(json.dumps(claim))
        try:
            done = time_limit.run([*command, str(path)], limit)
            answer = done.stdout.splitlines()[0] if done.stdout else ''
            if answer not in ('equivalent', 'different', 'unknown') or done.returncode != ('equivalent', 'different', 'unknown').index(answer):
                answer = 'error'
                reason = f'exit {done.returncode}: {done.stdout.strip()} {done.stderr.strip()}'
            elif answer == 'unknown':
                reason = ' '.join(done.stdout.splitlines()[1:]).strip()
        except subprocess.TimeoutExpired:
            answer, reason = 'timeout', f'no answer after {limit} seconds'
        except OSError as error:
            answer, reason = 'error', str(error)
    return pair['name'], answer, time.monotonic() - start, reason


def has_branch(pair):
    """Whether either side has a branch or a direct jump (excluding return)."""
    return any(int(w, 16) & 127 in (0x63, 0x6f)
               for side in ('left', 'right') for w in pair[side])


def recorded():
    """The verdicts in the recorded table, by the name of the pair."""
    rows = re.findall(r'^\| (\S+) \| (equivalent|different) \|', RESULTS.read_text(encoding='utf-8'), re.M)
    return dict(rows)


def ask_again(pairs, answers, before, command, limit):
    """The answers, where each pair without its recorded verdict was asked once more with nothing else running.

    If there are more than ten such pairs, a busy computer is not the reason, and the answers stay as they are.
    """
    again = [i for i, (name, answer, _, _) in enumerate(answers) if answer != before.get(name, answer)]
    if len(again) > 10:
        return answers
    second = list(answers)
    for i in again:
        second[i] = ask(pairs[i], command, limit)
        print(f'{answers[i][0]}: {answers[i][1]}, asked again alone: {second[i][1]}')
    return second


def run(args):
    pairs = [p for source in sources(args.names) for p in json.loads(source.with_suffix('.json').read_text())]
    before = recorded()
    if args.command is None:
        subprocess.run(['lake', 'build'], cwd=ROOT, check=True)
        args.command = shlex.quote(str(ROOT / '.lake/build/bin/matchmark')) + ' compare --fresh --seconds 120'
    if args.only:
        pairs = [p for p in pairs if p['name'] == args.only]
        if not pairs:
            raise ValueError(f'no pair named {args.only}')
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        answers = list(pool.map(lambda p: ask(p, shlex.split(args.command), args.limit), pairs))
    # A second try does not excuse an error, a timeout or the opposite verdict.
    broken = any(a in ('error', 'timeout') or a not in ('unknown', before.get(n, a)) for n, a, _, _ in answers)
    answers = ask_again(pairs, answers, before, shlex.split(args.command), args.limit)
    given = {name: answer for name, answer, _, _ in answers}
    missing = [name for name in before if given.get(name) != before[name]]
    lost = missing if not args.names and not args.only else [name for name in missing if name in given]
    for name in lost:
        print(f'{name}: {given.get(name, "no such pair")}, the recorded verdict is {before[name]}')
    settled = sum(a in ('equivalent', 'different') for _, a, _, _ in answers)
    within = sum(a in ('equivalent', 'different') and seconds <= 120
                 for _, a, seconds, _ in answers)
    table = f'# Arithmetic benchmark\n\n{settled} of {len(answers)} pairs settled; {within} within 120 seconds.\n\n'
    for label, with_branch in [('Without branches or jumps', False), ('With branches or jumps', True)]:
        group = [a for p, a in zip(pairs, answers) if has_branch(p) == with_branch]
        count = sum(a in ('equivalent', 'different') for _, a, _, _ in group)
        fast = sum(a in ('equivalent', 'different') and seconds <= 120 for _, a, seconds, _ in group)
        table += f'{label}: {len(group)} pairs; {count} settled, {fast} within 120 seconds.\n\n'
    table += '| Pair | Verdict | Seconds | Reason |\n|---|---|---:|---|\n'
    for n, a, seconds, reason in answers:
        reason = ' '.join(reason.split())
        if len(reason) > 200:
            reason = reason[:199] + '…'
        reason = reason.replace('|', r'\|')
        table += f'| {n} | {a} | {seconds:.2f} | {reason} |\n'
    output = Path(args.output)
    if missing and output.resolve() == RESULTS.resolve():
        output = output.with_name('results-new.md')
    output.write_text(table, encoding='utf-8')
    print(f'{settled} of {len(answers)} settled, {len(lost)} recorded verdicts lost; table: {output}')
    return int(bool(lost) or broken)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['build', 'try', 'run'])
    parser.add_argument('names', nargs='*')
    parser.add_argument('--only')
    parser.add_argument('--jobs', type=int, default=4, choices=range(1, 5))
    parser.add_argument('--limit', type=float, default=150)
    parser.add_argument('--command')
    parser.add_argument('--output', default=str(RESULTS))
    args = parser.parse_args()
    try:
        return build(args.names) if args.action == 'build' else try_sources(args.names) if args.action == 'try' else run(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    raise SystemExit(main())
