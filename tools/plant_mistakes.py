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
    ('branch condition eq', '| .eq, a, b => a == b', '| .eq, a, b => a != b'),
    ('branch condition ne', '| .ne, a, b => a != b', '| .ne, a, b => a == b'),
    ('branch condition lt', '| .lt, a, b => a.slt b', '| .lt, a, b => a.ult b'),
    ('branch condition ge', '| .ge, a, b => !a.slt b', '| .ge, a, b => a.slt b'),
    ('branch condition ltu', '| .ltu, a, b => a.ult b', '| .ltu, a, b => a.slt b'),
    ('branch condition geu', '| .geu, a, b => !a.ult b', '| .geu, a, b => a.ult b'),
    ('branch offset piece 1', "((w.extractLsb' 31 1) ++ (w.extractLsb' 7 1)", "((w.extractLsb' 30 1) ++ (w.extractLsb' 7 1)"),
    ('branch offset piece 2', "w.extractLsb' 7 1", "w.extractLsb' 6 1"),
    ('branch offset piece 3', "w.extractLsb' 25 6", "w.extractLsb' 24 6"),
    ('branch offset piece 4', "w.extractLsb' 8 4", "w.extractLsb' 9 4"),
    ('branch offset sign extension', "(w.extractLsb' 25 6) ++ (w.extractLsb' 8 4) ++ 0#1).signExtend 32", "(w.extractLsb' 25 6) ++ (w.extractLsb' 8 4) ++ 0#1).setWidth 32"),
    ('jump offset piece 1', "((w.extractLsb' 31 1) ++ (w.extractLsb' 12 8)", "((w.extractLsb' 30 1) ++ (w.extractLsb' 12 8)"),
    ('jump offset piece 2', "w.extractLsb' 12 8", "w.extractLsb' 11 8"),
    ('jump offset piece 3', "(w.extractLsb' 20 1) ++ (w.extractLsb' 21 10)", "(w.extractLsb' 19 1) ++ (w.extractLsb' 21 10)"),
    ('jump offset piece 4', "w.extractLsb' 21 10", "w.extractLsb' 20 10"),
    ('jump offset sign extension', "(w.extractLsb' 20 1) ++ (w.extractLsb' 21 10) ++ 0#1).signExtend 32", "(w.extractLsb' 20 1) ++ (w.extractLsb' 21 10) ++ 0#1).setWidth 32"),
    ('branch funct3 0', 'funct3 = 0#3 then some Branch.eq', 'funct3 = 2#3 then some Branch.eq'),
    ('branch funct3 1', 'funct3 = 1#3 then some Branch.ne', 'funct3 = 2#3 then some Branch.ne'),
    ('branch funct3 4', 'funct3 = 4#3 then some Branch.lt', 'funct3 = 2#3 then some Branch.lt'),
    ('branch funct3 5', 'funct3 = 5#3 then some Branch.ge', 'funct3 = 2#3 then some Branch.ge'),
    ('branch funct3 6', 'funct3 = 6#3 then some Branch.ltu', 'funct3 = 2#3 then some Branch.ltu'),
    ('branch funct3 7', 'funct3 = 7#3 then some Branch.geu', 'funct3 = 2#3 then some Branch.geu'),
    ('branch opcode', 'opcode = 0x63#7', 'opcode = 0x62#7'),
    ('jump opcode', 'opcode = 0x6f#7', 'opcode = 0x6e#7'),
    ('jump x0', 'opcode = 0x6f#7 ∧ rd = 0#5', 'opcode = 0x6f#7 ∧ rd = 1#5'),
    ('target nonnegative', 'byte ≥ 0 ∧ byte % 4 = 0', 'byte % 4 = 0'),
    ('target alignment', 'byte % 4 = 0', 'byte % 2 = 0'),
    ('target bound', 'byte / 4 < code.length', 'byte / 4 ≤ code.length'),
    ('branch not taken', 'else some (.at (index + 1) r)', 'else (target code index offset).map (Next.at · r)'),
    ('signed comparison uses unsigned', 'if a.slt b then', 'if a.ult b then'),
    ('return keeps low bit', 'read r 1#5 &&& 0xfffffffe#32', 'read r 1#5'),
    ('return to 2 counts as aligned', 'e.target &&& 3#32', 'e.target &&& 1#32'),
    ('return to 4 counts as misaligned', 'e.target &&& 3#32', 'e.target &&& 7#32'),
    ('subtract adds', '| .sub, a, b => a - b', '| .sub, a, b => a + b'),
    ('add subtracts', '| .add, a, b => a + b', '| .add, a, b => a - b'),
    ('left shift goes right', 'a <<< (b &&& 31#32)', 'a >>> (b &&& 31#32)'),
    ('left shift uses six bits', 'a <<< (b &&& 31#32)', 'a <<< (b &&& 63#32)'),
    ('unsigned comparison uses signed', 'if a.ult b then', 'if a.slt b then'),
    ('xor uses or', 'a ^^^ b', 'a ||| b'),
    ('logical right shift uses six bits', 'a >>> (b &&& 31#32)', 'a >>> (b &&& 63#32)'),
    ('logical right shift goes left', 'a >>> (b &&& 31#32)', 'a <<< (b &&& 31#32)'),
    ('arithmetic right shift uses six bits', "a.sshiftRight' (b &&& 31#32)", "a.sshiftRight' (b &&& 63#32)"),
    ('arithmetic right shift is logical', "a.sshiftRight' (b &&& 31#32)", 'a >>> (b &&& 31#32)'),
    ('or uses and', 'a ||| b', 'a &&& b'),
    ('and uses or', '| .and, a, b => a &&& b', '| .and, a, b => a ||| b'),
    ('zero register reads stored value', 'if i = 0#5 then 0#32 else r i', 'r i'),
    ('write wrong register', 'if j = i then v else r j', 'if j = i + 1 then v else r j'),
    ('opcode field shifted', "let opcode := w.extractLsb' 0 7", "let opcode := w.extractLsb' 1 7"),
    ('destination field shifted', "let rd := w.extractLsb' 7 5", "let rd := w.extractLsb' 8 5"),
    ('funct3 field shifted', "let funct3 := w.extractLsb' 12 3", "let funct3 := w.extractLsb' 13 3"),
    ('first source field shifted', "let rs1 := w.extractLsb' 15 5", "let rs1 := w.extractLsb' 16 5"),
    ('second source field shifted', "let rs2 := w.extractLsb' 20 5", "let rs2 := w.extractLsb' 21 5"),
    ('funct7 field shifted', "let funct7 := w.extractLsb' 25 7", "let funct7 := w.extractLsb' 24 7"),
    ('return encoding changed', 'w = 0x00008067#32', 'w = 0x00008066#32'),
    ('lui opcode changed', 'opcode = 0x37#7', 'opcode = 0x36#7'),
    ('register opcode changed', 'opcode = 0x33#7', 'opcode = 0x32#7'),
    ('immediate opcode changed', 'opcode = 0x13#7', 'opcode = 0x12#7'),
    ('lui mask loses one bit', 'w &&& 0xfffff000#32', 'w &&& 0xffffe000#32'),
    ('immediate is zero extended', "(w.extractLsb' 20 12).signExtend 32", "(w.extractLsb' 20 12).setWidth 32"),
    ('immediate field shifted', "(w.extractLsb' 20 12).signExtend 32", "(w.extractLsb' 19 12).signExtend 32"),
    ('shift immediate altered', '(rs2.setWidth 32)', '((rs2 + 1).setWidth 32)'),
    ('register operands swapped', '.reg op rd rs1 rs2\n  else', '.reg op rd rs2 rs1\n  else'),
    ('register execution swaps inputs', 'op.eval (read r rs1) (read r rs2)', 'op.eval (read r rs2) (read r rs1)'),
    ('immediate execution swaps inputs', 'op.eval (read r rs1) value', 'op.eval value (read r rs1)'),
    ('lui writes wrong value', '| .lui rd value => write r rd value', '| .lui rd value => write r rd (value + 1)'),
    ('zero funct7 changed', 'if funct7 = 0#7 then', 'if funct7 = 1#7 then'),
    ('alternate funct7 changed', 'funct7 = 0x20#7', 'funct7 = 0x21#7'),
    ('decode add as sub', 'if funct3 = 0#3 then some .add', 'if funct3 = 0#3 then some .sub'),
    ('decode sll as srl', 'funct3 = 1#3 then some .sll', 'funct3 = 1#3 then some .srl'),
    ('decode slt as sltu', 'funct3 = 2#3 then some .slt', 'funct3 = 2#3 then some .sltu'),
    ('decode sltu as slt', 'funct3 = 3#3 then some .sltu', 'funct3 = 3#3 then some .slt'),
    ('decode xor as or', 'funct3 = 4#3 then some .xor', 'funct3 = 4#3 then some .or'),
    ('decode srl as sra', 'funct3 = 5#3 then some .srl', 'funct3 = 5#3 then some .sra'),
    ('decode or as xor', 'funct3 = 6#3 then some .or', 'funct3 = 6#3 then some .xor'),
    ('decode and as or', 'else some .and', 'else some .or'),
    ('decode sub as add', 'funct3 = 0#3 then some .sub', 'funct3 = 0#3 then some .add'),
    ('decode sra as srl', 'funct3 = 5#3 then some .sra', 'funct3 = 5#3 then some .srl'),
    ('shift immediate funct3 changed', 'funct3 = 1#3 ∨ funct3 = 5#3', 'funct3 = 2#3 ∨ funct3 = 5#3'),
    ('right shift immediate funct3 changed', 'funct3 = 1#3 ∨ funct3 = 5#3', 'funct3 = 1#3 ∨ funct3 = 4#3'),
    ('immediate decode uses alternate funct7', '(decodeOp funct3 0#7)', '(decodeOp funct3 0x20#7)'),
    ('step advances two instructions', 'some (.at (index + 1) (exec r i))', 'some (.at (index + 2) (exec r i))'),
]

def run(command, cwd):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=300)

def prepare(folder):
    for path in ('Matchmark', 'Tests'):
        shutil.copytree(ROOT / path, folder / path)
    for path in ('lakefile.toml', 'lean-toolchain'):
        shutil.copy2(ROOT / path, folder / path)
    (folder / 'PlantCheck.lean').write_text('''import Tests.ModelCheck
open Tests Tests.ModelCheck
def main : IO UInt32 := do
  let decode ← file "Tests/data/decode.txt" 23624 checkDecode
  let execute ← file "Tests/data/execute.txt" 4200 checkExecute
  let sail ← file "Tests/data/execute-sail.txt" 4200 checkExecute
  let branch ← branchFile
  if !decode.failures.isEmpty then IO.println "NOTICED: objdump comparison"
  if !execute.failures.isEmpty then IO.println "NOTICED: QEMU comparison"
  if !sail.failures.isEmpty then IO.println "NOTICED: Sail comparison"
  if !branch.failures.isEmpty then IO.println "NOTICED: branch QEMU comparison"
  if !direct.failures.isEmpty then IO.println "NOTICED: direct model test"
  IO.println "CHECK COMPLETED"
  return 0
''')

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
        if baseline.returncode or 'CHECK COMPLETED' not in baseline.stdout or 'NOTICED:' in baseline.stdout:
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
            if check.returncode or 'CHECK COMPLETED' not in check.stdout:
                print(f'{name}: comparison failed to run\n{check.stdout}', file=sys.stderr)
                return 2
            noticed = [line.removeprefix('NOTICED: ') for line in check.stdout.splitlines()
                       if line.startswith('NOTICED: ')]
            if noticed:
                print(f"{name}: noticed by {', '.join(noticed)}", flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0

if __name__ == '__main__':
    sys.exit(main())
