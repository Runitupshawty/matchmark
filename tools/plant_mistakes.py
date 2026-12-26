#!/usr/bin/env python3
"""Build isolated copies of the model with one deliberate error at a time."""
import argparse
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODEL = Path('Matchmark/Trusted/RV32.lean')
# Commutative operand swaps, such as swapping the inputs of add, change nothing and are omitted.
MISTAKES = [
    ('signed comparison uses unsigned', 'if a.slt b then', 'if a.ult b then'),
    ('return keeps low bit', 'read r 1#5 &&& 0xfffffffe#32', 'read r 1#5'),
    ('subtract adds', '| .sub, a, b => a - b', '| .sub, a, b => a + b'),
]

def run(command, cwd):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=300)

def prepare(folder):
    for path in ('Matchmark', 'Tests'):
        shutil.copytree(ROOT / path, folder / path)
    for path in ('lakefile.toml', 'lean-toolchain'):
        shutil.copy2(ROOT / path, folder / path)
    (folder / 'PlantCheck.lean').write_text('''import Tests.ModelCheck\nopen Tests.ModelCheck\ndef main : IO UInt32 := do\n  let result ← suite.run\n  for failure in result.failures do IO.eprintln failure\n  return if result.failures.isEmpty then 0 else 1\n''')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', action='append', help='run the named mistake (repeatable)')
    args = parser.parse_args()
    selected = [m for m in MISTAKES if not args.only or m[0] in args.only]
    if not selected or (args.only and set(args.only) != {m[0] for m in selected}):
        parser.error('unknown or empty selection')
    source = (ROOT / MODEL).read_text()
    with tempfile.TemporaryDirectory(prefix='matchmark-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        baseline = run(['lake', 'build', 'Tests.ModelCheck'], folder)
        if baseline.returncode:
            print('baseline build failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        baseline = run(['lake', 'env', 'lean', '--run', 'PlantCheck.lean'], folder)
        if baseline.returncode:
            print('baseline comparison failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        missed = []
        for name, old, new in selected:
            if source.count(old) != 1:
                print(f'{name}: expected exactly one matching place', file=sys.stderr)
                return 2
            (folder / MODEL).write_text(source.replace(old, new, 1))
            build = run(['lake', 'build', 'Tests.ModelCheck'], folder)
            if build.returncode:
                print(f'{name}: build failed, not counted as noticed\n{build.stdout}', file=sys.stderr)
                return 2
            check = run(['lake', 'env', 'lean', '--run', 'PlantCheck.lean'], folder)
            if check.returncode == 1:
                print(f'{name}: noticed by recorded comparison or model test', flush=True)
            elif check.returncode == 0:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
            else:
                print(f'{name}: comparison crashed\n{check.stdout}', file=sys.stderr)
                return 2
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0

if __name__ == '__main__':
    sys.exit(main())
