#!/usr/bin/env python3
"""Check the supported examples with Z3: pip install z3-solver.

This independent bit-vector interpreter checks actual instruction words, every
compared register and every compared byte of memory. It is evidence, not part of
Matchmark's trusted proof checker.
"""
import argparse
import json
from pathlib import Path
import z3

from exhaustive import CASES, branch_offset, destination, jump_offset, layout, validate

ROOT = Path(__file__).resolve().parent
MASK = (1 << 32) - 1
NAMES = {name: register for register, name in enumerate(
    'zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6'.split())}
MEMORY = 32  # the memory's place behind the registers
# Loops whose number of rounds comes from a register that Z3 cannot follow over all that the claim allows.
# Z3 checks the counts below the bound here, and the text says what covers the remaining counts.
ROUNDS = {
    'loops-in-step': ('a1', 12, 'For larger counts both loops add the same words in the same order: the left '
                      'reads a0 + 4*a3 for a3 = 0 to a1 - 1, and the right reads a0 and adds 4 to it until it '
                      'reaches a0 + 4*a1, which does not wrap because a1 is below 0x40000000.'),
    'loops-in-step-sub': ('a1', 12, ''),
    'crc32-table': ('a1', 2, 'For every length that the claim allows: exhaustive.py runs the machine words '
                    'natively on all buffers of 0 to 4 bytes, with the buffer and the table at fixed addresses.'),
    'crc32-table-wrong': ('a1', 2, ''),
}


def num(x):
    return z3.BitVecVal(x & MASK, 32)


def meets(condition, regs, memory=()):
    """What a condition of a RISC-V claim says, with the parts of memory that the claim names."""
    if 'apart' in condition:
        return apart(*[next(part for part in memory if part['name'] == name) for name in condition['apart']], regs)
    value = regs[NAMES[condition['register']]]
    if 'below' in condition:
        return z3.ULT(value, num(int(condition['below'], 0)))
    if 'multipleOf' in condition:
        return z3.URem(value, num(condition['multipleOf'])) == num(0)
    return value == num(int(condition['equals'], 0))


def start(part, regs):
    """The address of the first byte in a part of memory that a claim names."""
    offset = part.get('offset', 0)
    return regs[NAMES[part['at']]] + num(int(offset, 0) if isinstance(offset, str) else offset)


def has(part, regs, address, size):
    """Whether all these bytes are in the part."""
    # 33 bits, because a part may have 2^32 bytes
    return z3.ULE(z3.ZeroExt(1, address - start(part, regs)) + size, z3.BitVecVal(part['bytes'], 33))


def apart(one, other, regs):
    """Whether no byte is in both parts: from the start of each, the other one begins behind the last byte."""
    distance = start(other, regs) - start(one, regs)
    return z3.And(z3.UGE(z3.ZeroExt(1, distance), z3.BitVecVal(one['bytes'], 33)),
                  z3.UGE(z3.ZeroExt(1, -distance), z3.BitVecVal(other['bytes'], 33)))


def given_bytes(part, folder):
    """The numbers that a part holds when the code is entered: words, lowest byte first, or the bytes of a file."""
    holds = part['holds']
    if isinstance(holds, dict):
        return (folder / holds['file']).read_bytes()
    return b''.join((int(word, 0) & MASK).to_bytes(4, 'little') for word in holds)


def holds(part, regs, folder):
    """Whether memory holds the given numbers of a part."""
    first = start(part, regs)
    return z3.And(*[regs[MEMORY][first + num(i)] == z3.BitVecVal(byte, 8)
                    for i, byte in enumerate(given_bytes(part, folder))])


def may_use(claim, regs, address, size, store):
    return z3.And(z3.URem(address, num(size)) == num(0),
                  z3.Or(*[has(part, regs, address, size) for part in claim['memory']
                          if not store or part['access'] != 'read']))


def may_change(claim, regs, address):
    """Whether this byte may be different at the end."""
    inside = [(part['access'], has(part, regs, address, 1)) for part in claim['memory']]
    return z3.And(z3.Or(*[here for _, here in inside]),
                  *[z3.Not(here) for access, here in inside if access != 'scratch'])


def differ(given, seconds):
    """A function that says whether two addresses differ for every input for which `given` is true."""
    known = {}

    def check(one, other):
        distance = z3.simplify(one - other)
        name = distance.sexpr()
        if name not in known:
            solver = z3.Solver()
            solver.set(timeout=seconds * 1000)
            solver.add(given, distance == 0)
            known[name] = solver.check() == z3.unsat
        return known[name]
    return check


def choose(data, offset):
    """The byte of `data` at this offset: a choice for each bit of the offset, which Z3 decides fast."""
    bits = (len(data) - 1).bit_length()
    values = [z3.BitVecVal(byte, 8) for byte in data] + [z3.BitVecVal(0, 8)] * ((1 << bits) - len(data))
    for bit in range(bits):
        here = z3.simplify(z3.Extract(bit, bit, offset) == 1)
        values = [z3.simplify(z3.If(here, values[i + 1], values[i])) for i in range(0, len(values), 2)]
    return values[0]


def load(memory, address, differ, constants=()):
    """The byte at this address. Stores that are always somewhere else are left out, which keeps the terms small."""
    while z3.is_store(memory):
        before, place, value = memory.children()
        if z3.is_true(z3.simplify(place == address)):
            return value
        if not differ(place, address):
            break
        memory = before
    value = memory[address]
    if not z3.is_store(memory):
        for first, data in constants:
            offset = z3.simplify(address - first)
            value = z3.If(z3.ULT(offset, num(len(data))), choose(data, offset), value)
    return value


def execute(code, initial, seconds=120, uses=None, given=z3.BoolVal(True), constants=()):
    """For each way through the code its condition and what the registers hold at the end.

    Only the ways that an input takes for which `given` is true.
    `constants` has the start and the bytes of each large part whose numbers the claim gives: a load gets them
    from there, unless a store may have changed them.
    With the list `uses`, the code may load and store. Then the memory is behind the registers, in `initial`
    as at the end, and the list gets each access: the condition of its path, address, size, whether it stores.
    """
    words, starts = layout(code)
    paths = [(0, initial[:], given, 0)]
    exits = []
    elsewhere = differ(given, seconds)
    while paths:
        index, regs, condition, steps = paths.pop()
        if steps >= 10000:
            raise ValueError('execution exceeds 10000 steps')
        if not 0 <= index < len(words):
            raise ValueError('execution leaves the code')
        w = words[index]
        validate(w, multiply=True, memory=uses is not None)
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
            for dest, guard in [(destination(starts, index, branch_offset(w)), test), (index + 1, z3.Not(test))]:
                possible = z3.simplify(z3.And(condition, guard))
                solver = z3.Solver()
                solver.set(timeout=seconds * 1000)
                solver.add(possible)
                result = solver.check()
                if result == z3.unknown:
                    raise ValueError('Z3 could not decide whether a path is feasible')
                if result == z3.sat:
                    paths.append((dest, regs[:], possible, steps + 1))
            continue
        if opcode == 0x6f and rd == 0:
            paths.append((destination(starts, index, jump_offset(w)), regs, condition, steps + 1))
            continue
        if opcode in (0x03, 0x23):
            size, store = 1 << (f3 & 3), opcode == 0x23
            offset = f7 << 5 | rd if store else w >> 20
            places = [x + num(offset - (offset >> 11 << 12) + i) for i in range(size)]
            uses.append((condition, places[0], size, store))
            if store:
                for i, place in enumerate(places):
                    regs[MEMORY] = z3.Store(regs[MEMORY], place, z3.Extract(8 * i + 7, 8 * i, regs[rs2]))
                paths.append((index + 1, regs, condition, steps + 1))
                continue
            v = load(regs[MEMORY], places[0], elsewhere, constants)
            for place in places[1:]:
                v = z3.Concat(load(regs[MEMORY], place, elsewhere, constants), v)
            if size < 4:
                v = (z3.ZeroExt if f3 & 4 else z3.SignExt)(32 - 8 * size, v)
            v = z3.simplify(v)
        elif opcode == 0x37:
            v = num(w & 0xfffff000)
        else:
            imm = (w >> 20) - (4096 if w & 0x80000000 else 0)
            y = regs[rs2] if opcode == 0x33 else num(imm)
            assert opcode in (0x13, 0x33), hex(w)
            if opcode == 0x33 and f7 == 1:
                a64, b64 = z3.SignExt(32, x), z3.SignExt(32, y)
                au, bu = z3.ZeroExt(32, x), z3.ZeroExt(32, y)
                if f3 == 0: v = x * y
                elif f3 == 1: v = z3.Extract(63, 32, a64 * b64)
                elif f3 == 2: v = z3.Extract(63, 32, a64 * bu)
                elif f3 == 3: v = z3.Extract(63, 32, au * bu)
                elif f3 == 4: v = z3.If(y == 0, num(MASK), x / y)
                elif f3 == 5: v = z3.If(y == 0, num(MASK), z3.UDiv(x, y))
                elif f3 == 6: v = z3.If(y == 0, x, z3.SRem(x, y))
                else: v = z3.If(y == 0, x, z3.URem(x, y))
            elif f3 == 0:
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


def arm_execute(words, initial, flags, align=None):
    """
    Interpret the Armv6-M instructions in these examples, using the Arm ARM A6.7. With `align` 4 the code
    starts at an address that is a multiple of four, here address 0.
    """
    regs, f = initial[:], flags[:]
    # the code in memory, the lowest byte of each halfword first
    memory = b''.join(int(word, 16).to_bytes(2, 'little') for word in words)
    for address in range(0, len(memory), 2):
        word = words[address // 2]
        w = int(word, 16)
        d, n, m = w & 7, (w >> 3) & 7, (w >> 6) & 7
        if w & 0xf800 == 0x4800:
            # LDR (literal) T1: from Align(PC, 4) + imm8 * 4, where PC is the address of the instruction plus 4
            if align != 4:
                raise ValueError('a load from the code needs code that starts at a multiple of four: ' + word)
            at = (address + 4) // 4 * 4 + (w & 255) * 4
            if at + 4 > len(memory):
                raise ValueError('the loaded word is not in the code: ' + word)
            regs[(w >> 8) & 7] = num(int.from_bytes(memory[at:at + 4], 'little'))
            continue
        if w == 0x4770:
            return regs, f, (regs[14] & num(1)) == num(1), regs[14] & num(0xfffffffe)
        if (w & 0xf800 == 0x2800 or w & 0xffc0 in (0x4280, 0x42c0, 0x4200)
                or w & 0xff00 == 0x4500):
            if w & 0xf800 == 0x2800:
                x, y, kind = regs[(w >> 8) & 7], num(w & 255), 'cmp'
            elif w & 0xff00 == 0x4500:
                rn, rm = (w & 7) | ((w >> 4) & 8), (w >> 3) & 15
                if rn == 15 or rm == 15 or (rn < 8 and rm < 8):
                    raise ValueError('unsupported Arm instruction: ' + word)
                x, y, kind = regs[rn], regs[rm], 'cmp'
            else:
                x, y = regs[d], regs[n]
                kind = {0x4280: 'cmp', 0x42c0: 'cmn', 0x4200: 'tst'}[w & 0xffc0]
            v = x - y if kind == 'cmp' else x + y if kind == 'cmn' else x & y
            f[0], f[1] = z3.Extract(31, 31, v) == 1, v == num(0)
            if kind != 'tst':
                sx, sy, sv = (z3.Extract(31, 31, a) for a in (x, y, v))
                f[2] = z3.UGE(x, y) if kind == 'cmp' else z3.ULT(v, x)
                f[3] = z3.And(sx != sy if kind == 'cmp' else sx == sy, sx != sv)
            continue
        if w & 0xff00 in (0x4400, 0x4600):
            # ADD (register) T2, ADD (SP plus register) and MOV (register) T1: four-bit register numbers, no flags
            rd, rm = (w & 7) | ((w >> 4) & 8), (w >> 3) & 15
            if rd == 15 or rm == 15:
                raise ValueError('unsupported Arm instruction: ' + word)
            v = regs[rm] if w & 0xff00 == 0x4600 else regs[rd] + regs[rm]
            # B1.4: writing SP clears its lowest two bits
            regs[rd] = v & num(0xfffffffc) if rd == 13 else v
            continue
        if w == 0xbf00:
            continue
        if w & 0xffc0 in (0xb200, 0xb240, 0xb280, 0xb2c0, 0xba00, 0xba40, 0xbac0):
            # SXTH, SXTB, UXTH, UXTB, REV, REV16 and REVSH, from the bytes of Rm with the lowest first; no flags
            b0, b1, b2, b3 = (z3.Extract(low + 7, low, regs[n]) for low in (0, 8, 16, 24))
            kind = w & 0xffc0
            if kind == 0xb200:
                v = z3.SignExt(16, z3.Concat(b1, b0))
            elif kind == 0xb240:
                v = z3.SignExt(24, b0)
            elif kind == 0xb280:
                v = z3.ZeroExt(16, z3.Concat(b1, b0))
            elif kind == 0xb2c0:
                v = z3.ZeroExt(24, b0)
            elif kind == 0xba00:
                v = z3.Concat(b0, b1, b2, b3)
            elif kind == 0xba40:
                v = z3.Concat(b2, b3, b0, b1)
            else:
                v = z3.SignExt(16, z3.Concat(b0, b1))
            regs[d] = v
            continue
        if w & 0xfe00 in (0x1800, 0x1a00, 0x1c00, 0x1e00) or w & 0xf800 in (0x3000, 0x3800) or w & 0xffc0 == 0x4240:
            if w & 0xffc0 == 0x4240:
                x, y, subtract = num(0), regs[n], True
            elif w & 0xf800 in (0x3000, 0x3800):
                d = (w >> 8) & 7
                x, y, subtract = regs[d], num(w & 255), (w & 0xf800) == 0x3800
            else:
                x = regs[n]
                y = num(m) if w & 0x0400 else regs[m]
                subtract = bool(w & 0x0200)
            v = x - y if subtract else x + y
            sx, sy, sv = z3.Extract(31, 31, x), z3.Extract(31, 31, y), z3.Extract(31, 31, v)
            f[2] = z3.UGE(x, y) if subtract else z3.ULT(v, x)
            f[3] = z3.And(sx != sy if subtract else sx == sy, sx != sv)
        elif w & 0xf800 in (0x0000, 0x0800, 0x1000):
            kind, amount = w >> 11, (w >> 6) & 31
            x = regs[n]
            if kind == 0:
                v = x << amount
                if amount:
                    f[2] = z3.Extract(32 - amount, 32 - amount, x) == 1
            else:
                amount = amount or 32
                v = z3.LShR(x, amount) if kind == 1 else x >> amount
                f[2] = z3.Extract(amount - 1, amount - 1, x) == 1
        elif w & 0xf800 == 0x2000:
            d, v = (w >> 8) & 7, num(w & 255)
        elif w & 0xffc0 in (0x4140, 0x4180):
            # ADC and SBC (register), through the manual's AddWithCarry: add in 34 bits, where nothing is lost
            x, y = regs[d], regs[n] if w & 0xffc0 == 0x4140 else ~regs[n]
            carry = z3.If(f[2], z3.BitVecVal(1, 34), z3.BitVecVal(0, 34))
            unsigned = z3.ZeroExt(2, x) + z3.ZeroExt(2, y) + carry
            signed = z3.SignExt(2, x) + z3.SignExt(2, y) + carry
            v = z3.Extract(31, 0, unsigned)
            f[2], f[3] = z3.ZeroExt(2, v) != unsigned, z3.SignExt(2, v) != signed
        elif w & 0xffc0 == 0x4000:
            v = regs[d] & regs[n]
        elif w & 0xffc0 == 0x4040:
            v = regs[d] ^ regs[n]
        elif w & 0xffc0 == 0x4300:
            v = regs[d] | regs[n]
        elif w & 0xffc0 == 0x4380:
            v = regs[d] & ~regs[n]
        elif w & 0xffc0 == 0x43c0:
            v = ~regs[n]
        elif w & 0xffc0 in (0x4080, 0x4100, 0x41c0):
            x, amount = regs[d], regs[n] & num(255)
            kind = w & 0xffc0
            if kind == 0x4080:
                v = x << amount
                carry = z3.Extract(31, 31, x << (amount - num(1))) == 1
                carry = z3.If(z3.ULE(amount, num(32)), carry, z3.BoolVal(False))
            elif kind == 0x4100:
                v = x >> amount
                carry = z3.Extract(0, 0, x >> (amount - num(1))) == 1
            else:
                v = z3.RotateRight(x, amount)
                carry = z3.Extract(31, 31, v) == 1
            f[2] = z3.If(amount == num(0), f[2], carry)
        elif w & 0xffc0 == 0x40c0:
            x = regs[d]
            amount = regs[n] & num(255)
            v = z3.LShR(x, amount)
            carry = z3.Extract(0, 0, z3.LShR(x, amount - num(1))) == 1
            f[2] = z3.If(amount == num(0), f[2], z3.If(z3.ULE(amount, num(32)), carry, z3.BoolVal(False)))
        else:
            raise ValueError('unsupported Arm instruction: ' + word)
        regs[d] = v
        f[0], f[1] = z3.Extract(31, 31, v) == 1, v == num(0)
    raise ValueError('Arm program does not return')


def arm_evidence(claim, expected, seconds=120):
    regs = [z3.BitVec('arm_r%d' % i, 32) for i in range(15)]
    flags = [z3.Bool('arm_' + f) for f in 'NZCV']
    left, lf, lr, lt = arm_execute(claim['left'], regs, flags, claim.get('align'))
    right, rf, rr, rt = arm_execute(claim['right'], regs, flags, claim.get('align'))
    solver = z3.Solver()
    solver.set(timeout=seconds * 1000)
    for cond in claim.get('assume', []):
        name = cond.get('register')
        if name:
            idx = {'sp': 13, 'lr': 14}.get(name, int(name[1:]) if name.startswith('r') else -1)
            if 'bit' in cond:
                solver.add(z3.Extract(cond['bit'], cond['bit'], regs[idx]) == cond['equals'])
            elif 'below' in cond:
                solver.add(z3.ULT(regs[idx], num(int(cond['below'], 0))))
            else:
                solver.add(regs[idx] == num(int(cond['equals'], 0)))
        else:
            solver.add(flags['NZCV'.index(cond['flag'])] == bool(cond['equals']))
    # A non-returning permitted input is not a counterexample: the claim is undecided.
    assert solver.check() == z3.sat, 'no permitted input or solver timeout'
    solver.push()
    solver.add(z3.Or(z3.Not(lr), z3.Not(rr)))
    assert solver.check() == z3.unsat, 'a permitted input may not return'
    solver.pop()
    ignored = set()
    for name in claim.get('mayDiffer', []):
        if '-' in name:
            a, b = name.split('-'); ignored.update(range(int(a[1:]), int(b[1:]) + 1))
        else:
            ignored.add({'sp': 13, 'lr': 14}.get(name, int(name[1:]) if name.startswith('r') else -1))
    differences = [left[i] != right[i] for i in range(15) if i not in ignored]
    if claim.get('compareFlags', False):
        differences += [a != b for a, b in zip(lf, rf)]
    solver.add(z3.Or(lt != rt, *differences))
    result = solver.check()
    assert result != z3.unknown, solver.reason_unknown()
    truth = 'equivalent' if result == z3.unsat else 'different'
    assert truth == expected['truth'], (truth, expected['truth'])
    if truth == 'equivalent':
        return 'Z3 {} found no difference or failure to return for any permitted input; reproduce with python3 examples/evidence.py --processor armv6-m.'.format(z3.get_version_string())
    # Prefer a witness that can be replayed by the QEMU trial harness.
    solver.push()
    solver.add(*[regs[i] == num(0x12340000 + i) for i in range(8, 13)],
               regs[13] == num(0x20004000), regs[14] == num(0x12345679))
    trial = solver.check()
    if trial != z3.sat:
        solver.pop()
        assert solver.check() == z3.sat
    model = solver.model()
    values = [model.eval(x, model_completion=True).as_long() for x in regs]
    bits = [int(z3.is_true(model.eval(x, model_completion=True))) for x in flags]
    return 'Z3 {} counterexample: registers {}; flags NZCV {}; reproduce with python3 examples/evidence.py --processor armv6-m.'.format(z3.get_version_string(), ', '.join('r{}=0x{:08x}'.format(i, x) for i, x in enumerate(values)), ''.join(map(str, bits)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--processor', help='check only examples for this processor')
    parser.add_argument('--seconds', type=int, default=120)
    parser.add_argument('names', nargs='*')
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error('--seconds must be positive')
    known = {p.parent.name for p in ROOT.glob('*/claim.json')}
    unknown = set(args.names) - known
    if unknown:
        parser.error('unknown example: ' + ', '.join(sorted(unknown)))
    for path in sorted(ROOT.glob('*/claim.json')):
        if args.names and path.parent.name not in args.names:
            continue
        claim = json.loads(path.read_text())
        if args.processor and claim['processor'] != args.processor:
            continue
        expected_path = path.with_name('expected.json')
        expected = json.loads(expected_path.read_text())
        if claim['processor'] == 'armv6-m':
            expected['evidence'] = arm_evidence(claim, expected, args.seconds)
        elif path.parent.name.startswith('unsupported-'):
            assert claim['left'] == claim['right']
            reason = {'unsupported-load': 'the claim names no memory that the code may use',
                      'unsupported-multiply': 'the claim is about an RV32I processor, which does not have this instruction'}
            expected['evidence'] = f'The instruction sequences are identical; {reason[path.parent.name]}. This is equality of the code, not a verdict about the claim.'
        elif path.parent.name == 'missing-ret':
            expected['evidence'] = 'Neither sequence has a ret, so in the model both run past their end and never return. Neither verdict is true.'
        else:
            regs = [num(0)] + [z3.BitVec('r%d' % i, 32) for i in range(1, 32)]
            uses = [] if claim.get('memory') else None
            if uses is not None:
                regs.append(z3.Array('memory', z3.BitVecSort(32), z3.BitVecSort(8)))
            given = z3.And(*[meets(condition, regs, claim.get('memory', [])) for condition in claim.get('assume', [])],
                           *[holds(part, regs, path.parent) for part in claim.get('memory', []) if 'holds' in part])
            if path.parent.name in ROUNDS:
                counter, bound, _ = ROUNDS[path.parent.name]
                given = z3.And(given, z3.ULT(regs[NAMES[counter]], num(bound)))
            constants = [(start(part, regs), given_bytes(part, path.parent))
                         for part in claim.get('memory', []) if 'holds' in part and part['bytes'] > 64]
            left, right = (execute(claim[side], regs, args.seconds, uses, given, constants)
                           for side in ('left', 'right'))
            solver = z3.Solver()
            solver.set(timeout=args.seconds * 1000)
            solver.add(given)
            if uses:
                solver.push()
                solver.add(z3.Or(*[z3.And(condition, z3.Not(may_use(claim, regs, address, size, store)))
                                   for condition, address, size, store in uses]))
                result = solver.check()
                assert result != z3.unknown, (path, solver.reason_unknown())
                assert result == z3.unsat, (path, 'a load or store that the claim does not allow')
                solver.pop()
            # Match the register exclusions in each claim.
            groups = {'t0-t6': {5, 6, 7, 28, 29, 30, 31},
                      'a0-a7': set(range(10, 18)), 'a1-a7': set(range(11, 18)),
                      'a2-a5': set(range(12, 16))}
            ignored = set()
            for group in claim.get('mayDiffer', []):
                assert group in groups, (path, group)
                ignored.update(groups[group])
            alternatives = [(lc, l, rc, r) for lc, l in left for rc, r in right]
            byte = z3.BitVec('byte', 32)  # any address
            compared = z3.BoolVal(False) if uses is None else z3.Not(may_change(claim, regs, byte))
            solver.add(z3.Or(*[z3.And(lc, rc, z3.Or(*[l[i] != r[i] for i in range(32) if i not in ignored],
                *([] if uses is None else [z3.And(compared, l[MEMORY][byte] != r[MEMORY][byte])])))
                for lc, l, rc, r in alternatives]))
            result = solver.check()
            assert result != z3.unknown, (path, solver.reason_unknown())
            truth = 'equivalent' if result == z3.unsat else 'different'
            assert truth == expected['truth'], (path, truth)
            if truth == 'equivalent':
                expected['evidence'] = 'Z3 {} found no differing compared register for any 32-bit register inputs satisfying the claim; reproduce with examples/evidence.py.'.format(z3.get_version_string())
                if uses is not None:
                    expected['evidence'] = 'Z3 {} found no differing compared register or byte for any registers and memory satisfying the claim, and no load or store that the claim does not allow; reproduce with examples/evidence.py.'.format(z3.get_version_string())
                if path.parent.name in ROUNDS:
                    counter, bound, reason = ROUNDS[path.parent.name]
                    expected['evidence'] = expected['evidence'].replace(
                        'satisfying the claim', f'satisfying the claim with {counter} below {bound}') + ' ' + reason
                if path.parent.name in CASES:
                    expected['evidence'] += ' Native exhaustive check: all 2^32 input values were checked, applying any assumption; reproduce with examples/exhaustive.py.'
            else:
                model = solver.model()
                vals = [model.eval(v, model_completion=True).as_long() for v in regs[:32]]
                _, left, _, right = next((lc, l, rc, r) for lc, l, rc, r in alternatives
                    if z3.is_true(model.eval(z3.And(lc, rc), model_completion=True)))
                differences = [(i, model.eval(left[i], model_completion=True).as_long(), model.eval(right[i], model_completion=True).as_long()) for i in range(32) if i not in ignored and model.eval(left[i] != right[i], model_completion=True)]
                initial = ', '.join('x{}=0x{:08x}'.format(i, v) for i,v in enumerate(vals) if v)
                reproduce = 'Reproduce with examples/evidence.py and Z3 {}.'.format(z3.get_version_string())
                if uses is not None:
                    number = lambda term: model.eval(term, model_completion=True).as_long()
                    read = sorted({number(address + i) for condition, address, size, store in uses
                                   if not store and z3.is_true(model.eval(condition, model_completion=True))
                                   for i in range(size)} | ({number(byte)} if not differences else set()))
                    rows = []  # neighbours together
                    for place in read:
                        if not rows or place != rows[-1][0] + len(rows[-1][1]):
                            rows.append((place, []))
                        rows[-1][1].append(number(regs[MEMORY][num(place)]))
                    bytes_held = ''.join(f', {bytes(row).hex(" ")} in memory from 0x{place:08x} on'
                                         for place, row in rows if any(row))
                else:
                    bytes_held = ''
                if differences:
                    i, a, b = differences[0]
                    expected['evidence'] = 'Concrete input: {} (all other registers zero){}; x{} is 0x{:08x} on the left and 0x{:08x} on the right. '.format(initial or 'all registers zero', bytes_held, i, a, b) + reproduce
                else:
                    a, b = number(left[MEMORY][byte]), number(right[MEMORY][byte])
                    expected['evidence'] = f'Concrete input: {initial or "all registers zero"} (all other registers zero){bytes_held}; at the end the byte at 0x{number(byte):08x} is 0x{a:02x} on the left and 0x{b:02x} on the right. ' + reproduce
        expected_path.write_text(json.dumps(expected, indent=2) + '\n')
        print(path.parent.name, expected['truth'])


if __name__ == '__main__':
    main()
