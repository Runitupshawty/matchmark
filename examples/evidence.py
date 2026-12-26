#!/usr/bin/env python3
"""Check the supported examples with Z3: pip install z3-solver.

This independent bit-vector interpreter checks actual instruction words and every
compared register. It is evidence, not part of Matchmark's trusted proof checker.
"""
import json
from pathlib import Path
import z3

ROOT = Path(__file__).resolve().parent
MASK = (1 << 32) - 1
NAMES = {'a0': 10, 'a1': 11}


def num(x):
    return z3.BitVecVal(x & MASK, 32)


def execute(words, initial):
    regs = initial[:]
    for index, hexword in enumerate(words):
        w = int(hexword, 16)
        if w == 0x8067:
            assert index == len(words) - 1
            return regs
        opcode, rd, f3, rs1, rs2, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25
        x = regs[rs1]
        if opcode == 0x37:
            v = num(w & 0xfffff000)
        else:
            imm = (w >> 20) - (4096 if w & 0x80000000 else 0)
            y = regs[rs2] if opcode == 0x33 else num(imm)
            assert opcode in (0x13, 0x33), hex(w)
            if f3 == 0:
                v = x - y if opcode == 0x33 and f7 == 0x20 else x + y
            elif f3 == 1:
                v = x << (y & 31)
            elif f3 == 2:
                v = z3.If(x < y, num(1), num(0))
            elif f3 == 3:
                v = z3.If(z3.ULT(x, y), num(1), num(0))
            elif f3 == 4:
                v = x ^ y
            elif f3 == 5:
                if opcode == 0x13:
                    y = num(rs2)
                v = x >> (y & 31) if f7 == 0x20 else z3.LShR(x, y & 31)
            elif f3 == 6:
                v = x | y
            else:
                v = x & y
        if rd:
            regs[rd] = v
    raise ValueError('missing return')


def main():
    for path in sorted(ROOT.glob('*/claim.json')):
        claim = json.loads(path.read_text())
        expected_path = path.with_name('expected.json')
        expected = json.loads(expected_path.read_text())
        if path.parent.name.startswith('unsupported-'):
            assert claim['left'] == claim['right']
            expected['evidence'] = 'The instruction sequences are identical; the model does not execute this instruction. This is equality of the code, not a verdict under the current model.'
        elif path.parent.name == 'missing-ret':
            expected['evidence'] = 'Neither sequence has a ret, so in the model both run past their end and never return. Neither verdict is true.'
        else:
            regs = [num(0)] + [z3.BitVec('r%d' % i, 32) for i in range(1, 32)]
            left, right = execute(claim['left'], regs), execute(claim['right'], regs)
            solver = z3.Solver()
            solver.set(timeout=30000)
            for condition in claim.get('assume', []):
                value = regs[NAMES[condition['register']]]
                if 'below' in condition:
                    solver.add(z3.ULT(value, num(int(condition['below'], 0))))
                else:
                    solver.add(value == num(int(condition['equals'], 0)))
            # Match the register exclusions in each claim.
            groups = {'t0-t6': {5, 6, 7, 28, 29, 30, 31},
                      'a1-a7': set(range(11, 18))}
            ignored = set()
            for group in claim.get('mayDiffer', []):
                assert group in groups, (path, group)
                ignored.update(groups[group])
            solver.add(z3.Or(*[left[i] != right[i] for i in range(32) if i not in ignored]))
            result = solver.check()
            assert result != z3.unknown, (path, solver.reason_unknown())
            truth = 'equivalent' if result == z3.unsat else 'different'
            assert truth == expected['truth'], (path, truth)
            if truth == 'equivalent':
                expected['evidence'] = 'Z3 {} found no differing compared register for any 32-bit register inputs satisfying the claim; reproduce with examples/evidence.py.'.format(z3.get_version_string())
                from exhaustive import CASES
                if path.parent.name in CASES:
                    expected['evidence'] += ' Native exhaustive check: all 2^32 input values were checked, applying any assumption; reproduce with examples/exhaustive.py.'
            else:
                model = solver.model()
                vals = [model.eval(v, model_completion=True).as_long() for v in regs]
                differences = [(i, model.eval(left[i], model_completion=True).as_long(), model.eval(right[i], model_completion=True).as_long()) for i in range(32) if i not in ignored and model.eval(left[i] != right[i], model_completion=True)]
                initial = ', '.join('x{}=0x{:08x}'.format(i, v) for i,v in enumerate(vals) if v)
                i, a, b = differences[0]
                expected['evidence'] = 'Concrete input: {} (all other registers zero); x{} is 0x{:08x} on the left and 0x{:08x} on the right. Reproduce with examples/evidence.py and Z3 {}.'.format(initial or 'all registers zero', i, a, b, z3.get_version_string())
        expected_path.write_text(json.dumps(expected, indent=2) + '\n')
        print(path.parent.name, expected['truth'])


if __name__ == '__main__':
    main()
