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
    'loops-two-to-one': ('a1', 12, 'For larger counts both loops add the same words in the same order: both read a0 '
                         'and add to it until it reaches a0 + 4*a1, which does not wrap because a1 is below '
                         '0x40000000. The right side adds the word at a0 + 4 in the same round and moves by 8, and it '
                         'does not step over the end because a1 is even.'),
    'sum-forward-backward': ('a1', 12, 'For larger counts both loops add the same words, and a sum does not depend on '
                             'their order: the left reads a0 + 4*a3 for a3 = 0 to a1 - 1, and the right reads '
                             'a0 + 4*a1 after taking 1 from a1 until it is 0, which does not wrap because a1 is '
                             'below 0x40000000.'),
    'loops-behind-a-check': ('a1', 12, 'For larger counts both loops add the same words in the same order: both read a0 '
                             'and add 4 to it until it is a0 + 4*a1, which does not wrap because a1 is below '
                             '0x40000000. The test at the end comes after the first word, and both sides return '
                             'before the loop if a1 is 0.'),
    'negatives-to-zero': ('a1', 6, 'For larger counts both loops write 0 over the same words: both read the word at a0 '
                          'and add 4 to the address until it is a0 + 4*a1, which does not wrap because a1 is below '
                          '0x1000, and a store changes only the word that its own round has read.'),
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
    if 'signed' in condition:
        half = 1 << (condition['signed'] - 1)
        return z3.ULT(value + num(half), num(2 * half))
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


def calculate(w, regs):
    """What a calculation of RV32IM puts into its register."""
    opcode, f3, rs2, f7 = w & 127, (w >> 12) & 7, (w >> 20) & 31, w >> 25
    x = regs[(w >> 15) & 31]
    if opcode == 0x37:
        return num(w & 0xfffff000)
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
    return v


def branch_test(w, x, y):
    """When a conditional branch of RV32I is taken."""
    return {0: x == y, 1: x != y, 4: x < y, 5: x >= y, 6: z3.ULT(x, y), 7: z3.UGE(x, y)}[(w >> 12) & 7]


def possible(conditions, seconds):
    """Whether some input meets all the conditions."""
    solver = z3.Solver()
    solver.set(timeout=seconds * 1000)
    solver.add(*conditions)
    result = solver.check()
    if result == z3.unknown:
        raise ValueError('Z3 could not decide whether a path is feasible')
    return result == z3.sat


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
            test = branch_test(w, x, regs[rs2])
            for dest, guard in [(destination(starts, index, branch_offset(w)), test), (index + 1, z3.Not(test))]:
                both = z3.simplify(z3.And(condition, guard))
                if possible([both], seconds):
                    paths.append((dest, regs[:], both, steps + 1))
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
        else:
            v = calculate(w, regs)
        if rd:
            regs[rd] = v
        paths.append((index + 1, regs, condition, steps + 1))
    return exits


def arm_condition(number, flags):
    """The condition with this number from the table of the Arm ARM A6.3, for the flags N, Z, C and V."""
    n, z, c, v = flags
    base = [z, c, n, v, z3.And(c, z3.Not(z)), n == v, z3.And(n == v, z3.Not(z))][number >> 1]
    return z3.Not(base) if number & 1 else base


def arm_execute(words, initial, flags, align=None, start=0, back=500):
    """
    Interpret the Armv6-M instructions in these examples, using the Arm ARM A6.7, from the byte `start` of the
    code. With `align` 4 the code starts at an address that is a multiple of four, here address 0. Both ways of a
    branch are run, and its condition chooses between the results. If all inputs go the same way, as at the end of a
    loop with a fixed number of rounds, only that way is run. A branch back has to be such a branch, and at most `back` of
    them are followed.
    """
    regs, f = initial[:], flags[:]
    # the code in memory, the lowest byte of each halfword first
    memory = b''.join(int(word, 16).to_bytes(2, 'little') for word in words)
    for address in range(start, len(memory), 2):
        word = words[address // 2]
        w = int(word, 16)
        d, n, m = w & 7, (w >> 3) & 7, (w >> 6) & 7
        if w & 0xf800 == 0xe000 or w & 0xf000 == 0xd000 and w & 0x0f00 < 0x0e00:
            # B T2 and B T1: the offset is a signed number of halfwords from PC, the address of the instruction plus 4
            always = w & 0xf800 == 0xe000
            bits = 11 if always else 8
            offset = w & ((1 << bits) - 1)
            if offset >> (bits - 1):
                offset -= 1 << bits
            target = address + 4 + 2 * offset
            if not 0 <= target < len(memory):
                raise ValueError('a branch out of the code: ' + word)
            condition = z3.BoolVal(True) if always else arm_condition((w >> 8) & 15, f)
            known = z3.simplify(condition)
            if z3.is_true(known):
                if target <= address:
                    back -= 1
                    if back < 0:
                        raise ValueError('too many branches back: ' + word)
                return arm_execute(words, regs, f, align, target, back)
            other = arm_execute(words, regs, f, align, address + 2, back)
            if z3.is_false(known):
                return other
            if target <= address:
                raise ValueError('a branch back that some inputs take and others do not: ' + word)
            taken = arm_execute(words, regs, f, align, target, back)

            def choose(one, two):
                return z3.If(condition, one, two)
            return (list(map(choose, taken[0], other[0])), list(map(choose, taken[1], other[1])),
                    choose(taken[2], other[2]), choose(taken[3], other[3]))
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



# Claims with calls (format 3): a concrete run of each side, in which a function that is only named answers
# the same on both sides. A difference shows `different` if every call meets the conditions of docs/design/calls.md.
# If no run shows a difference, Z3 compares the two sides for all inputs and answers.

KEPT = {2, 3, 4, 8, 9, *range(18, 28)}  # sp, gp, tp, s0-s11
STACK = (0x7000, 0x8000)  # the stack: from this address up to the one before the second
START_SP, RETURN = 0x7f00, 0x100
USES = ('read', 'write', 'fill', 'scratch')  # what a function may do with a part of memory
GROUPS = {'t0-t6': [5, 6, 7, 28, 29, 30, 31], 'a0-a7': list(range(10, 18)), 'a1-a7': list(range(11, 18))}


def registers(names):
    return [r for name in names for r in GROUPS.get(name, [NAMES.get(name)])]


def signed(value, bits):
    return value - (1 << bits) if value >> (bits - 1) & 1 else value


def place_of(part):
    """How far the part begins behind its register."""
    return int(part.get('offset', '0'), 0)


def run_side(claim, side, inputs, answers):
    """
    The calls of one side as (name, values of the arguments, bytes that the function reads, memory outside of the
    stack), and the registers and memory at its end.
    """
    words = {}
    for piece in claim[side]:
        for i, word in enumerate(piece['code']):
            assert len(word) == 8, 'only 32-bit instructions'
            words[int(piece['at'], 0) + 4 * i] = int(word, 16)
    named = {int(g[side], 0): g for g in claim['calls']}
    regs = [0] * 32
    for r, v in inputs.items():
        regs[r] = v
    regs[1], regs[2] = RETURN, START_SP
    memory, events = {}, []
    pc = int(claim['function'][side], 0)
    for _ in range(10000):
        if pc == RETURN:
            return events, regs, memory
        if pc in named:  # a call of a function that is only named, or a jump to it in place of a call and a return
            g = named[pc]
            sp = regs[2]
            assert sp % 16 == 0 and STACK[0] + g.get('stack', 0) <= sp <= STACK[1], 'a call that does not count'
            outside = sorted((a, v) for a, v in memory.items() if not STACK[0] <= a < STACK[1] and v)
            parts = [([(regs[NAMES[part['at']]] + place_of(part) + i) & MASK for i in range(part['bytes'])],
                      part['access']) for part in g.get('memory', [])]
            events.append((g['name'], tuple(regs[r] for r in registers(g['arguments'] + g.get('mayRead', []))),
                           [[memory.get(a, 0) for a in part] for part, access in parts if access != 'fill'], outside))
            answer, back = answers[len(events) - 1], regs[1]
            for r in range(1, 32):
                if r in registers(g['results']) or r not in KEPT:
                    regs[r] = answer
            for part in claim['function'].get('memory', []):  # memory outside of the stack gets the same bytes
                if part['at'] == 'sp':
                    continue
                at = (inputs.get(NAMES[part['at']], 0) + place_of(part)) & MASK
                assert not STACK[0] <= at < STACK[1]
                for i in range(part['bytes']):
                    memory[at + i] = answer >> (8 * (i % 4)) & 255
            for part, access in parts:  # and so do the parts in the stack to which the function writes
                for i, a in enumerate(part):
                    if STACK[0] <= a < STACK[1] and access in ('write', 'fill'):
                        memory[a] = answer >> (8 * (i % 4)) & 255
            pc, regs[0] = back, 0
            continue
        w = words[pc]
        opcode, rd, f3, rs1, rs2 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31
        x, y, imm = regs[rs1], regs[rs2], signed(w >> 20, 12)
        following = pc + 4
        if opcode == 0x6f:  # jal
            offset = signed((w >> 31) << 20 | ((w >> 12) & 255) << 12 | ((w >> 20) & 1) << 11 | ((w >> 21) & 1023) << 1, 21)
            value, following = pc + 4, (pc + offset) & MASK
        elif opcode == 0x67:  # jalr
            value, following = pc + 4, (x + imm) & ~1 & MASK
        elif opcode == 0x63:
            offset = signed((w >> 31) << 12 | ((w >> 7) & 1) << 11 | ((w >> 25) & 63) << 5 | ((w >> 8) & 15) << 1, 13)
            taken = {0: x == y, 1: x != y, 4: signed(x, 32) < signed(y, 32), 5: signed(x, 32) >= signed(y, 32),
                     6: x < y, 7: x >= y}[f3]
            pc = (pc + offset) & MASK if taken else pc + 4
            continue
        elif opcode == 0x37:
            value = w & 0xfffff000
        elif opcode == 0x03:
            at, size = (x + imm) & MASK, 1 << (f3 & 3)
            value = sum(memory.get((at + i) & MASK, 0) << (8 * i) for i in range(size))
            if not f3 & 4:
                value = signed(value, 8 * size) & MASK
        elif opcode == 0x23:
            at, size = (x + signed((w >> 25) << 5 | rd, 12)) & MASK, 1 << f3
            for i in range(size):
                memory[(at + i) & MASK] = y >> (8 * i) & 255
            pc += 4
            continue
        elif opcode in (0x13, 0x33):
            other = y if opcode == 0x33 else imm & MASK
            alternative = opcode == 0x33 and w >> 30 & 1 or opcode == 0x13 and f3 == 5 and w >> 30 & 1
            assert opcode == 0x13 or w >> 25 in (0, 0x20), 'an instruction of an extension'
            value = {0: x - other if opcode == 0x33 and alternative else x + other,
                     1: x << (other & 31), 2: int(signed(x, 32) < signed(other, 32)), 3: int(x < other),
                     4: x ^ other, 5: (signed(x, 32) >> (other & 31)) if alternative else x >> (other & 31),
                     6: x | other, 7: x & other}[f3]
        else:
            raise ValueError(f'instruction {w:08x} is not covered')
        if rd:
            regs[rd] = value & MASK
        pc = following
    raise ValueError('a run of more than 10000 steps')


def first_difference(claim, left, right):
    """Where the two runs differ in a way that docs/design/calls.md counts, in words, or `None`."""
    (left_events, left_regs, left_memory), (right_events, right_regs, right_memory) = left, right
    for k in range(max(len(left_events), len(right_events))):
        one = left_events[k] if k < len(left_events) else None
        other = right_events[k] if k < len(right_events) else None
        if one is None or other is None or one[0] != other[0]:
            name = lambda event: f'calls {event[0]}' if event else 'returns'
            return f'at call {k + 1} the left side {name(one)} and the right side {name(other)}'
        if one[1] != other[1]:
            return f'at call {k + 1} of {one[0]} the arguments are {one[1]} on the left and {other[1]} on the right'
        if one[2] != other[2]:
            return f'at call {k + 1} of {one[0]} the memory that it reads differs'
        if one[3] != other[3]:  # the function could tell the sides apart, so what follows perhaps does not count
            return None
    counted = sorted(set(registers(claim['function']['results'])) | KEPT)
    for r in counted:
        if left_regs[r] != right_regs[r]:
            return f'at the end x{r} is 0x{left_regs[r]:08x} on the left and 0x{right_regs[r]:08x} on the right'
    outside = lambda memory: {a: v for a, v in memory.items() if not STACK[0] <= a < STACK[1]}
    if outside(left_memory) != outside(right_memory):
        return 'at the end memory outside of the stack differs'
    for part in claim['function'].get('memory', []):
        if part['at'] == 'sp' and part['access'] in ('write', 'fill'):
            for a in range(START_SP + place_of(part), START_SP + place_of(part) + part['bytes']):
                if left_memory.get(a, 0) != right_memory.get(a, 0):
                    return f'at the end the byte at 0x{a:08x} differs'
    return None


def places(part):
    """The bytes of a part that the compared function gets, as (register, distance from its first value)."""
    return [(NAMES[part['at']], place_of(part) + i) for i in range(part['bytes'])]


def symbolic_side(claim, side, initial, answers, taken):
    """
    Like `run_side`, for all inputs that take one way through the code: the calls as (function, registers, where its
    parts are, memory), and the registers and memory at the end. `taken` says for the condition of a branch whether
    this way takes it. `answers` has what a call answers, by its number and the name of the function. A byte of memory is
    named by a register and how far it is behind the register's first value.
    """
    function = claim['function']
    words = {int(piece['at'], 0) + 4 * i: int(word, 16) for piece in claim[side] for i, word in enumerate(piece['code'])}
    named = {int(g[side], 0): g for g in claim['calls']}
    regs, stack = initial[:], function.get('stack', 0)
    uses = {}  # what the function may do with each byte that its caller gives it
    for part in function.get('memory', []):
        for place in places(part):
            uses.setdefault(place, set()).add(part['access'])

    def unknown(bits):
        return z3.FreshConst(z3.BitVecSort(bits), side)  # nothing says that the other side has the same

    memory = {place: unknown(8) if access == {'fill'} else z3.BitVec('byte %d behind x%d' % place[::-1], 8)
              for place, access in uses.items()}

    def find(value):
        for base in {2, *(base for base, _ in uses)}:
            distance = z3.simplify(value - initial[base])
            if z3.is_bv_value(distance):
                return base, signed(distance.as_long(), 32)
        raise AssertionError('an address that is not in the memory of the function')

    def allowed(place, write, below=0):
        """Whether the byte is in the stack frame, at or above the stack pointer, or in a part from the caller."""
        frame = place[0] == 2 and below <= place[1] < 0
        return frame or bool(uses.get(place, set()) & ({'write', 'fill', 'scratch'} if write else {*USES}))

    events = []
    pc = num(int(function[side], 0))
    for _ in range(10000):
        pc = z3.simplify(pc)
        if not z3.is_bv_value(pc):
            assert z3.eq(pc, z3.simplify(initial[1])), 'a jump to an address that is not known'
            return events, regs, memory
        at = pc.as_long()
        if at in named:
            g = named[at]
            base, depth = find(regs[2])
            assert base == 2 and depth % 16 == 0 and g.get('stack', 0) - stack <= depth <= 0, 'too little stack'
            assert g.get('returns', True), 'a function that the evidence does not cover'
            parts = []
            for part in g.get('memory', []):
                base, first = find(regs[NAMES[part['at']]] + num(place_of(part)))
                parts.append([(base, first + i) for i in range(part['bytes'])])
                assert all(allowed(place, part['access'] != 'read', depth) for place in parts[-1]), 'memory of others'
            everything = [place for part in parts for place in part]
            assert len(everything) == len(set(everything)), 'parts that share a byte'
            for place in everything:
                memory.setdefault(place, unknown(8))
            events.append((g, regs[:], parts, dict(memory)))
            call = len(events), g['name']
            if call not in answers:
                answers[call] = ([z3.FreshConst(z3.BitVecSort(32), 'answer') for _ in range(32)],
                                 [[z3.FreshConst(z3.BitVecSort(8), 'answer') for _ in part] for part in parts])
            results, pc = registers(g['results']), regs[1]
            numbers, contents = answers[call]
            regs = [num(0)] + [numbers[r] if r in results else regs[r] if r in KEPT else unknown(32)
                               for r in range(1, 32)]
            # The bytes below the stack pointer are gone, and a byte that is perhaps outside of the stack can change.
            memory = {place: byte if place[0] == 2 else unknown(8)
                      for place, byte in memory.items() if place[0] != 2 or place[1] >= depth}
            for part, there, content in zip(g.get('memory', []), parts, contents):
                for place, byte in zip(there, content):
                    if part['access'] == 'scratch':
                        memory[place] = unknown(8)
                    elif part['access'] != 'read' or place[0] != 2:
                        memory[place] = byte
            continue
        w = words[at]
        opcode, rd, f3, rs1, rs2 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31
        validate(w if opcode not in (0x67, 0x6f) else 0x8067, memory=True)
        pc = num(at + 4)
        if opcode == 0x63:
            if taken(branch_test(w, regs[rs1], regs[rs2])):
                pc = num(at + branch_offset(w))
            continue
        if opcode == 0x6f:
            value, pc = pc, num(at + jump_offset(w))
        elif opcode == 0x67:
            assert f3 == 0 and w >> 20 == 0
            value, pc = pc, regs[rs1]  # `ra` at the start is even
        elif opcode in (0x03, 0x23):
            size, behind = 1 << (f3 & 3), w >> 25 << 5 | rd if opcode == 0x23 else w >> 20
            base, first = find(regs[rs1] + num(signed(behind, 12)))
            whole = size == 1 or base == 2 or any(
                NAMES.get(c.get('register')) == base and c.get('multipleOf', 1) % size == 0
                for c in function.get('assume', []))
            assert first % size == 0 and whole, 'an address that is perhaps no multiple of the size'
            there = [(base, first + i) for i in range(size)]
            assert all(allowed(place, opcode == 0x23, -stack) for place in there), 'memory of others'
            if opcode == 0x23:
                for i, place in enumerate(there):
                    memory[place] = z3.Extract(8 * i + 7, 8 * i, regs[rs2])
                continue
            value = z3.Concat(*[memory.setdefault(place, unknown(8)) for place in reversed(there)], z3.BitVecVal(0, 1))
            value = z3.Extract(8 * size, 1, value)
            if size < 4:
                value = (z3.ZeroExt if f3 & 4 else z3.SignExt)(32 - 8 * size, value)
        else:
            value = calculate(w, regs)
        if rd:
            regs[rd] = z3.simplify(value)
    raise ValueError('a run of more than 10000 steps')


def ways(claim, side, initial, answers, given, seconds):
    """Each way through a side that an input takes for which `given` holds: its conditions, and `symbolic_side`."""
    prefixes = [[]]
    while prefixes:
        choices, conditions, passed = prefixes.pop(), [*given], []

        def taken(test):
            test = z3.simplify(test)
            if z3.is_true(test) or z3.is_false(test):
                return z3.is_true(test)
            if len(passed) < len(choices):
                way = choices[len(passed)]
            else:
                way = possible([*conditions, test], seconds)
                if way and possible([*conditions, z3.Not(test)], seconds):
                    prefixes.append([*passed, False])
            passed.append(way)
            conditions.append(test if way else z3.Not(test))
            return way

        end = symbolic_side(claim, side, initial, answers, taken)
        yield conditions, end


def same_calls(claim, seconds):
    """Whether Z3 finds no way in which the two sides differ, whatever the called functions answer."""
    function, parts = claim['function'], claim['function'].get('memory', [])
    shared = set(registers(function['arguments'] + function.get('mayRead', []))) | {3, 4}
    assert all(part['at'] == 'sp' or NAMES[part['at']] in shared for part in parts), 'memory at two addresses'
    assert sum(part['bytes'] for part in parts) <= 4096, 'more memory than the evidence covers'
    for i, one in enumerate(parts):  # a byte has only one name if no two parts with a store share it
        for other in parts[:i]:
            assert one['at'] == other['at'] or one['access'] == other['access'] == 'read' or any(
                set(c.get('apart', [])) == {one['name'], other['name']} for c in function.get('assume', [])), \
                'parts that perhaps share a byte'
    sides = [[num(0)] + [z3.BitVec(f'x{r}' if r in shared else f'x{r}-{side}', 32) for r in range(1, 32)]
             for side in ('left', 'right')]
    given = [meets(condition, regs, parts) for condition in function.get('assume', []) for regs in sides]
    answers = {}
    return all(same_ends(claim, sides, left, right, conditions, seconds)
               for guard, left in ways(claim, 'left', sides[0], answers, given, seconds)
               for conditions, right in ways(claim, 'right', sides[1], answers, guard, seconds))


def same_ends(claim, sides, left_way, right_way, conditions, seconds):
    """Whether one way through each side has the same calls and the same end for all inputs with these conditions."""
    function, (left_events, left, left_memory), (right_events, right, right_memory) = claim['function'], left_way, right_way
    if [g['name'] for g, *_ in left_events] != [g['name'] for g, *_ in right_events]:
        return False
    wrong = []

    def compare(places, others, memory, other):
        wrong.extend(memory[place] != other[place_there] for place, place_there in zip(places, others))

    for (g, one, parts, memory), (_, other, others, memory_there) in zip(left_events, right_events):
        wrong += [one[r] != other[r] for r in {*registers(g['arguments'] + g.get('mayRead', [])), 3, 4}]
        wrong += [z3.Not(meets(condition, regs, g.get('memory', [])))
                  for condition in g.get('assume', []) for regs in (one, other)]
        for part, there, there_too in zip(g.get('memory', []), parts, others):
            frames = all(base == 2 and distance < 0 for base, distance in there + there_too)
            assert frames or there == there_too, 'a part at two places'
            if part['access'] != 'fill':
                compare(there, there_too, memory, memory_there)
        outside = [place for place in memory if place[0] != 2]
        compare(outside, outside, memory, memory_there)
    results = set(registers(function['results']))
    wrong += [left[r] != right[r] for r in results]
    wrong += [end[r] != initial[r] for end, initial in zip((left, right), sides) for r in KEPT - results]
    counted = [place for part in function.get('memory', []) if part['access'] != 'scratch' for place in places(part)]
    compare(counted, counted, left_memory, right_memory)
    return not possible([*conditions, z3.Or(*wrong)], seconds)


def calls_evidence(claim, expected, seconds):
    numbers = [0, 1, 2, 0x80000000, 0xffffffff]
    arguments = registers(claim['function']['arguments'] + claim['function'].get('mayRead', []))
    arguments += [NAMES[part['at']] for part in claim['function'].get('memory', []) if part['at'] != 'sp']
    for value in numbers:
        inputs = {r: value for r in arguments}
        for answer in numbers:
            answers = [answer] * 100
            found = first_difference(claim, run_side(claim, 'left', inputs, answers),
                                     run_side(claim, 'right', inputs, answers))
            if found:
                assert expected['truth'] == 'different'
                given = ''.join(f', x{r}=0x{v:08x}' for r, v in sorted(inputs.items()) if v)
                return (f'Concrete run of each side, with the stack from 0x{STACK[0]:08x} up to 0x{STACK[1]:08x}, '
                        f'sp=0x{START_SP:08x}, ra=0x{RETURN:08x}{given} (all other registers and memory zero), and '
                        f'each call answering 0x{answer:08x} in every register that it may change and in the parts '
                        f'of memory that the compared function gets: {found}. Reproduce with examples/evidence.py.')
    assert same_calls(claim, seconds), 'no difference found for a claim with calls, and Z3 does not say that there is none'
    assert expected['truth'] == 'equivalent'
    memory = any(g.get('memory') for g in [claim['function'], *claim['calls']])
    return (f'Z3 {z3.get_version_string()} found no difference for any registers {"and memory " if memory else ""}at the '
            'start and any answers of the called functions: the calls and their arguments, '
            f'{"the memory that each function gets, " if memory else ""}the results, and the registers that a function '
            'must leave as they were. Each side has its own numbers in every register that a called function may change'
            f'{" and in all memory that no description says to be the same" if memory else ""}. '
            'Reproduce with examples/evidence.py.')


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
        if claim.get('format') == 3:
            expected['evidence'] = calls_evidence(claim, expected, args.seconds)
        elif claim['processor'] == 'armv6-m':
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
                      'a1-a5': set(range(11, 16)), 'a1-a6': set(range(11, 17)), 'a2-a5': set(range(12, 16))}
            ignored = set()
            for group in claim.get('mayDiffer', []):
                assert group in groups, (path, group)
                ignored.update(groups[group])
            alternatives = [(lc, l, rc, r) for lc, l in left for rc, r in right]
            byte = z3.BitVec('byte', 32)  # any address
            compared = z3.BoolVal(False) if uses is None else z3.Not(may_change(claim, regs, byte))
            unequal = z3.Or(*[z3.And(lc, rc, z3.Or(*[l[i] != r[i] for i in range(32) if i not in ignored],
                *([] if uses is None else [z3.And(compared, l[MEMORY][byte] != r[MEMORY][byte])])))
                for lc, l, rc, r in alternatives])
            if path.parent.name in ROUNDS:
                # One count at a time: with a number in place of the register, both sides have the same addresses.
                counter, bound, _ = ROUNDS[path.parent.name]
                count = regs[NAMES[counter]]
                for number_of_rounds in range(bound):
                    value = num(number_of_rounds)
                    solver.push()
                    solver.add(count == value, z3.simplify(z3.substitute(unequal, (count, value))))
                    result = solver.check()
                    if result != z3.unsat:
                        break
                    solver.pop()
            else:
                solver.add(unequal)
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
