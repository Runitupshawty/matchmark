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
    paths = [(0, initial[:], z3.BoolVal(True), 0)]
    exits = []
    while paths:
        index, regs, condition, steps = paths.pop()
        if steps >= 10000:
            raise ValueError('execution exceeds 10000 steps')
        if not 0 <= index < len(words):
            raise ValueError('execution leaves the code')
        w = int(words[index], 16)
        if w == 0x8067:
            exits.append((condition, regs))
            continue
        opcode, rd, f3, rs1, rs2, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25
        x = regs[rs1]
        if opcode == 0x63:
            y = regs[rs2]
            tests = {0: x == y, 1: x != y, 4: x < y, 5: x >= y,
                     6: z3.ULT(x, y), 7: z3.UGE(x, y)}
            test = tests[f3]
            offset = (((w >> 31) & 1) << 12 | ((w >> 7) & 1) << 11 |
                      ((w >> 25) & 63) << 5 | ((w >> 8) & 15) << 1)
            offset -= 8192 if offset & 4096 else 0
            assert offset % 4 == 0
            for dest, guard in [(index + offset // 4, test), (index + 1, z3.Not(test))]:
                possible = z3.simplify(z3.And(condition, guard))
                solver = z3.Solver()
                solver.add(possible)
                result = solver.check()
                if result == z3.unknown:
                    raise ValueError('Z3 could not decide whether a path is feasible')
                if result == z3.sat:
                    paths.append((dest, regs[:], possible, steps + 1))
            continue
        if opcode == 0x6f and rd == 0:
            offset = (((w >> 31) & 1) << 20 | ((w >> 12) & 255) << 12 |
                      ((w >> 20) & 1) << 11 | ((w >> 21) & 1023) << 1)
            offset -= 1 << 21 if offset & (1 << 20) else 0
            assert offset % 4 == 0
            paths.append((index + offset // 4, regs, condition, steps + 1))
            continue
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
        paths.append((index + 1, regs, condition, steps + 1))
    return exits


def main():
    for path in sorted(ROOT.glob('*/claim.json')):
        claim = json.loads(path.read_text())
        expected_path = path.with_name('expected.json')
        expected = json.loads(expected_path.read_text())
        if path.parent.name.startswith('unsupported-'):
            assert claim['left'] == claim['right']
            expected['evidence'] = ('The instruction sequences are identical; the equivalence search does not handle branches yet.' if path.parent.name == 'unsupported-branch' else 'The instruction sequences are identical; the model does not execute this instruction. This is equality of the code, not a verdict under the current model.')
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
            alternatives = [(lc, l, rc, r) for lc, l in left for rc, r in right]
            solver.add(z3.Or(*[z3.And(lc, rc, z3.Or(*[l[i] != r[i]
                for i in range(32) if i not in ignored])) for lc, l, rc, r in alternatives]))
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
                _, left, _, right = next((lc, l, rc, r) for lc, l, rc, r in alternatives
                    if z3.is_true(model.eval(z3.And(lc, rc), model_completion=True)))
                differences = [(i, model.eval(left[i], model_completion=True).as_long(), model.eval(right[i], model_completion=True).as_long()) for i in range(32) if i not in ignored and model.eval(left[i] != right[i], model_completion=True)]
                initial = ', '.join('x{}=0x{:08x}'.format(i, v) for i,v in enumerate(vals) if v)
                i, a, b = differences[0]
                expected['evidence'] = 'Concrete input: {} (all other registers zero); x{} is 0x{:08x} on the left and 0x{:08x} on the right. Reproduce with examples/evidence.py and Z3 {}.'.format(initial or 'all registers zero', i, a, b, z3.get_version_string())
        expected_path.write_text(json.dumps(expected, indent=2) + '\n')
        print(path.parent.name, expected['truth'])


if __name__ == '__main__':
    main()
