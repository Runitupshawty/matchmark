#!/usr/bin/env python3
"""Build and run the readable RV32I example claims."""
import argparse
import concurrent.futures
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / 'examples'
ANSWERS = ('equivalent', 'different', 'unknown')


def examples():
    return sorted(p for p in EXAMPLES.iterdir() if (p / 'claim.json').is_file())


def load(path):
    return json.loads(path.read_text())


def run_one(path, command, timeout):
    try:
        result = subprocess.run(command + ['compare', str(path / 'claim.json')], capture_output=True,
                                text=True, timeout=timeout)
        words = result.stdout.split()
        answer = words[0] if words else ''
        if answer not in ANSWERS or result.returncode != ANSWERS.index(answer):
            return None, 'invalid answer or exit status: {} {}'.format(result.returncode, result.stdout.strip())
        return answer, ''
    except subprocess.TimeoutExpired:
        return None, 'timeout after {} seconds'.format(timeout)
    except OSError as e:
        return None, str(e)


def evaluate(args):
    paths = examples()
    command = shlex.split(args.command) if args.command else [str(ROOT / '.lake/build/bin/matchmark')]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(lambda p: run_one(p, command, args.timeout), paths))
    wrong, changed, errors = [], [], []
    for path, (answer, error) in zip(paths, results):
        expected = load(path / 'expected.json')
        if error:
            errors.append('{}: {}'.format(path.name, error))
        elif expected['truth'] in ANSWERS[:2] and answer in ANSWERS[:2] and answer != expected['truth']:
            wrong.append('{}: WRONG VERDICT: {} (truth: {})'.format(path.name, answer, expected['truth']))
        elif answer != expected['today']:
            changed.append('{}: {} (recorded: {})'.format(path.name, answer, expected['today']))
    for heading, entries in [('WRONG VERDICTS', wrong), ('Errors', errors), ('Changed answers', changed)]:
        if entries:
            print(heading + ':', file=sys.stderr)
            for entry in entries:
                print('  ' + entry, file=sys.stderr)
    counts = {a: sum(answer == a for answer, _ in results) for a in ANSWERS}
    decidable = sum(load(p / 'expected.json')['truth'] in ANSWERS[:2] for p in paths)
    decided = sum(answer in ANSWERS[:2] and load(p / 'expected.json')['truth'] in ANSWERS[:2]
                  for p, (answer, _) in zip(paths, results))
    print('{} examples: {}; {} of {} decidable ones decided'.format(
        len(paths), ', '.join('{} {}'.format(counts[a], a) for a in ANSWERS), decided, decidable))
    if args.action == 'record' and not wrong and not errors:
        for path, (answer, _) in zip(paths, results):
            expected = load(path / 'expected.json')
            expected['today'] = answer
            (path / 'expected.json').write_text(json.dumps(expected, indent=2) + '\n')
        return 0
    return int(bool(wrong or errors or changed))


def compile_side(path, side):
    meta = load(path / 'build.json')[side]
    source = path / meta['source']
    with tempfile.TemporaryDirectory() as d:
        obj, binary = Path(d) / 'out.o', Path(d) / 'out.bin'
        flags = ['-march=rv32i', '-mabi=ilp32'] + meta.get('flags', [])
        subprocess.run(['riscv64-elf-gcc', *flags, '-c', str(source), '-o', str(obj)], check=True)
        subprocess.run(['riscv64-elf-objcopy', '-O', 'binary', '-j', '.text', str(obj), str(binary)], check=True)
        data = binary.read_bytes()
        if len(data) % 4:
            raise ValueError('code is not a whole number of instructions')
        return ['{:08x}'.format(int.from_bytes(data[i:i+4], 'little')) for i in range(0, len(data), 4)]


def rebuild():
    failures = 0
    for path in examples():
        claim = load(path / 'claim.json')
        for side in ('left', 'right'):
            try:
                actual = compile_side(path, side)
                if actual != claim[side]:
                    print('{} {}: expected {}, compiled {}'.format(path.name, side, claim[side], actual))
                    failures += 1
            except (OSError, ValueError, subprocess.CalledProcessError) as e:
                print('{} {}: {}'.format(path.name, side, e), file=sys.stderr)
                failures += 1
    print('Rebuilt {} examples; {} differences or errors'.format(len(examples()), failures))
    return int(bool(failures))


def table():
    lines = ['# Examples', '', 'Truth is independently checked; today is the last recorded Matchmark answer.', '',
             'Reproduce the independent evidence with `python3 examples/evidence.py` (requires the `z3-solver` Python package) and `python3 examples/exhaustive.py` (requires a C compiler; checks all 2^32 input values). Rebuild the instruction words with `python3 tools/examples.py rebuild` (requires the RISC-V cross compiler and objcopy).', '', 'Examples with unsupported instructions describe the equality of the code under ordinary execution; the current model cannot produce a verdict for them. The missing-return example has no verdict under the model.', '', '| Example | Truth | Today | Description |', '| --- | --- | --- | --- |']
    for p in examples():
        e = load(p / 'expected.json')
        lines.append('| [{}]({}/) | {} | {} | {} |'.format(p.name, p.name, e['truth'], e['today'], e['description']))
    (EXAMPLES / 'README.md').write_text('\n'.join(lines) + '\n')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['check', 'record', 'rebuild', 'table'])
    parser.add_argument('--command', help='command and optional arguments, quoted as in a shell')
    parser.add_argument('--timeout', type=float, default=10)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.timeout <= 0 or args.jobs <= 0:
        parser.error('timeout and jobs must be positive')
    return {'check': lambda: evaluate(args), 'record': lambda: evaluate(args),
            'rebuild': rebuild, 'table': table}[args.action]()


if __name__ == '__main__':
    sys.exit(main())
