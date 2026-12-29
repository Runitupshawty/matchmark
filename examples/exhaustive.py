#!/usr/bin/env python3
"""Exhaustively check one-input and buffer equivalences natively; requires a C compiler.

Translate the actual RV32I words, and the 16-bit instructions of the C extension,
into C unsigned-word operations, then execute all 2^32 values, or those that the
claim's conditions allow. For the claims in BUFFERS, the inputs are all buffers of every length
that the claim allows. This can take a long time. Other multi-input and difference evidence
is in evidence.py. Arithmetic right shift is expressed without signed C overflow.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CASES = ['assumed-nonnegative', 'absolute', 'absolute-branch', 'bit-count', 'bit-count-loop', 'byte-argument',
         'byte-swap', 'clear-low-bit', 'complement', 'compressed-bit-count', 'crc32-loop', 'double', 'early-return',
         'isolate-low-bit', 'leading-zeros', 'multiple-of-four', 'negate', 'nonzero', 'round-power-two', 'same-branch',
         'sign', 'signed-byte-argument', 'zero']
# a0 holds the address of a buffer, a1 its length and a2 the address of a table of given words
BUFFERS = ['crc32-table']
DATA, TABLE = 0x1000, 0x2000


def branch_offset(w):
    offset = (((w >> 31) & 1) << 12 | ((w >> 7) & 1) << 11 |
              ((w >> 25) & 63) << 5 | ((w >> 8) & 15) << 1)
    return offset - (8192 if offset & 4096 else 0)


def jump_offset(w):
    offset = (((w >> 31) & 1) << 20 | ((w >> 12) & 255) << 12 |
              ((w >> 20) & 1) << 11 | ((w >> 21) & 1023) << 1)
    return offset - (1 << 21 if offset & (1 << 20) else 0)


def expand(h):
    """The 32-bit instruction that a 16-bit one stands for, from the tables of the C extension in the
    RISC-V manual. Loads and stores are left out, as the interpreters have no memory."""
    def constant(signed=False, **fields):
        """`b12=(8, 4, 3)` says that bits 12, 11 and 10 are bits 8, 4 and 3 of the constant."""
        places = [(int(first[1:]) - i, bit) for first, bits in fields.items() for i, bit in enumerate(bits)]
        value = sum((h >> place & 1) << bit for place, bit in places)
        top = 1 << max(bit for _, bit in places)
        return value - 2 * top if signed and value & top else value

    def immediate(f3, rd, rs1, value):
        return (value & 0xfff) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | 0x13

    def register(f7, f3, rd, rs1, rs2):
        return f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | 0x33

    kind, rd, rs2 = (h & 3, h >> 13), h >> 7 & 31, h >> 2 & 31
    short, short2 = 8 + (h >> 7 & 7), 8 + (h >> 2 & 7)  # the forms with three bits name x8 to x15
    high = h >> 12 & 1
    six = constant(signed=True, b12=(5,), b6=(4, 3, 2, 1, 0))
    if kind == (0, 0) and h >> 5:  # c.addi4spn
        return immediate(0, short2, 2, constant(b12=(5, 4, 9, 8, 7, 6, 2, 3)))
    if kind == (1, 0):  # c.addi, c.nop
        return immediate(0, rd, rd, six)
    if kind == (1, 2):  # c.li
        return immediate(0, rd, 0, six)
    if kind == (1, 3) and six and rd == 2:  # c.addi16sp
        return immediate(0, 2, 2, constant(signed=True, b12=(9,), b6=(4, 6, 8, 7, 5)))
    if kind == (1, 3) and six:  # c.lui
        return (six & 0xfffff) << 12 | rd << 7 | 0x37
    if kind == (1, 4):
        which = h >> 10 & 3
        if which == 2:  # c.andi
            return immediate(7, short, short, six)
        if which < 2 and not high:  # c.srli, c.srai
            return immediate(5, short, short, rs2 | which << 10)
        if which == 3 and not high:  # c.sub, c.xor, c.or, c.and
            f7, f3 = [(32, 0), (0, 4), (0, 6), (0, 7)][h >> 5 & 3]
            return register(f7, f3, short, short, short2)
    if kind == (1, 5):  # c.j
        offset = constant(signed=True, b12=(11, 4, 9, 8, 10, 6, 7, 3, 2, 1, 5))
        return ((offset >> 20 & 1) << 31 | (offset >> 1 & 1023) << 21 | (offset >> 11 & 1) << 20 |
                (offset >> 12 & 255) << 12 | 0x6f)
    if kind in ((1, 6), (1, 7)):  # c.beqz, c.bnez
        offset = constant(signed=True, b12=(8, 4, 3), b6=(7, 6, 2, 1, 5))
        return ((offset >> 12 & 1) << 31 | (offset >> 5 & 63) << 25 | short << 15 | (kind[1] - 6) << 12 |
                (offset >> 1 & 15) << 8 | (offset >> 11 & 1) << 7 | 0x63)
    if kind == (2, 0) and not high:  # c.slli
        return immediate(1, rd, rd, rs2)
    if h == 0x8082:  # c.jr ra
        return 0x8067
    if kind == (2, 4) and rs2:  # c.mv, c.add
        return register(0, 0, rd, rd if high else 0, rs2)
    raise ValueError(f'unsupported instruction 0x{h:04x}')


def layout(code):
    """The code as 32-bit instructions, and the byte at which each of them starts."""
    words, starts, byte = [], [], 0
    for entry in code:
        words.append(expand(int(entry, 16)) if len(entry) == 4 else int(entry, 16))
        starts.append(byte)
        byte += len(entry) // 2
    return words, starts


def destination(starts, index, offset):
    """The number of the instruction to which a branch or jump leads."""
    byte = starts[index] + offset
    if byte not in starts:
        raise ValueError(f'a branch or jump leads to byte {byte}, where no instruction starts')
    return starts.index(byte)


def test(f, x, y):
    signed = '({} ^ 0x80000000u)'
    if f in (4, 5):
        x, y = signed.format(x), signed.format(y)
    return '{} {} {}'.format(x, {0: '==', 1: '!=', 4: '<', 5: '>=', 6: '<', 7: '>='}[f], y)


def validate(w, multiply=False, memory=False):
    """Accept only fully specified encodings used by the interpreters."""
    op, rd, f, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, w >> 25
    valid = (w == 0x8067 or op == 0x37 or
             (op == 0x63 and f in (0, 1, 4, 5, 6, 7)) or
             (op == 0x6f and rd == 0) or
             (memory and (op == 0x03 and f in (0, 1, 2, 4, 5) or op == 0x23 and f in (0, 1, 2))) or
             (op == 0x33 and (f7 == 0 or (f7 == 32 and f in (0, 5)) or
                              (multiply and f7 == 1))) or
             (op == 0x13 and (f not in (1, 5) or f7 == 0 or (f == 5 and f7 == 32))))
    if not valid:
        raise ValueError(f'unsupported instruction 0x{w:08x}')


def translate(code, name, memory=False):
    """A C function for the code. With `memory`, it takes a0, a1 and a2 and loads with `load`."""
    parameters = 'uint32_t x, uint32_t length, uint32_t table' if memory else 'uint32_t x'
    lines = ['static inline uint32_t {}({}) {{'.format(name, parameters),
             'uint32_t r[32] = {0}; r[10] = x;' + (' r[11] = length; r[12] = table;' if memory else '')]
    words, starts = layout(code)
    for index, w in enumerate(words):
        validate(w, memory=memory)
        if w & 127 == 0x23:
            raise ValueError('stores are not translated')
        lines.append('L{}: ;'.format(index))
        if w == 0x8067:
            lines.append('return r[10];')
            continue
        op, d, f, a, b, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25
        x = 'r[{}]'.format(a)
        if op == 0x63:
            condition = test(f, x, 'r[{}]'.format(b))
            lines.append('if ({}) goto L{};'.format(condition, destination(starts, index, branch_offset(w))))
            continue
        if op == 0x6f and d == 0:
            lines.append('goto L{};'.format(destination(starts, index, jump_offset(w))))
            continue
        y = 'r[{}]'.format(b) if op == 0x33 else '{}u'.format(((w >> 20) | (0xfffff000 if w & 0x80000000 else 0)))
        if op == 0x03:
            size = 1 << (f & 3)
            expr = 'load(r[{}] + {}, {}, length)'.format(a, y, size)
            if size < 4 and not f & 4:
                expr = '(uint32_t)(int32_t)(int{}_t){}'.format(8 * size, expr)
        elif op == 0x37:
            expr = '{}u'.format(w & 0xfffff000)
        elif f == 0:
            expr = '{} {} {}'.format(x, '-' if op == 0x33 and f7 == 32 else '+', y)
        elif f == 1:
            expr = '{} << ({} & 31)'.format(x, y)
        elif f == 2:
            expr = '(({} ^ 0x80000000u) < ({} ^ 0x80000000u))'.format(x, y)
        elif f == 3:
            expr = '{} < {}'.format(x, y)
        elif f == 4:
            expr = '{} ^ {}'.format(x, y)
        elif f == 5:
            y = '{}u'.format(b) if op == 0x13 else y
            expr = 'asr({}, {} & 31)'.format(x, y) if f7 == 32 else '{} >> ({} & 31)'.format(x, y)
        elif f == 6:
            expr = '{} | {}'.format(x, y)
        elif f == 7:
            expr = '{} & {}'.format(x, y)
        else:
            raise ValueError(hex(w))
        if d:
            lines.append('r[{}] = {};'.format(d, expr))
    lines.append('}')
    return '\n'.join(lines)


def allowed(claim):
    """The inputs that the claim allows. Its only conditions may be that a0 is below a number or a multiple of
    a power of two, or else that a0 is a small signed number: then the range starts below zero, and its negative
    numbers stand for the upper end of the 32-bit words."""
    conditions = claim.get('assume', [])
    signed = [c['signed'] for c in conditions if set(c) == {'register', 'signed'} and c['register'] == 'a0']
    if signed and len(signed) == len(conditions):
        half = 1 << (min(signed) - 1)
        return range(-half, half)
    below, step = 2**32, 1
    for condition in conditions:
        kind = set(condition) - {'register'}
        if condition.get('register') != 'a0' or kind not in ({'below'}, {'multipleOf'}):
            raise ValueError(f'unsupported condition {condition}')
        if kind == {'below'}:
            below = min(below, int(condition['below'], 0))
        else:
            step = max(step, condition['multipleOf'])
    return range(0, below, step)


def buffers(name):
    """Runs both sides of a claim in BUFFERS on every buffer of every length that the claim allows."""
    claim = json.loads((ROOT/name/'claim.json').read_text())
    assert claim['mayDiffer'] == ['t0-t6', 'a1-a7']
    data, table = claim['memory']
    assert (data['at'], table['at'], data['access'], table['access']) == ('a0', 'a2', 'read', 'read')
    below, multiple = claim['assume']
    assert below['register'] == 'a1' and int(below['below'], 0) == data['bytes'] + 1 <= 5
    assert multiple == {'register': 'a2', 'multipleOf': 4}
    words = [int(word, 0) for word in table['holds']]
    code = ['#include <stdint.h>', '#include <stdio.h>', '#include <stdlib.h>',
            'static inline uint32_t asr(uint32_t x, unsigned n) {return n ? ((x >> n) | ((0u - (x >> 31)) << (32-n))) : x;}',
            'static uint8_t buffer[4];',
            'static const uint32_t words[%d] = {%s};' % (len(words), ','.join('%uu' % word for word in words)),
            # stops at a load that leaves the buffer of this length or the table, or is not aligned
            'static inline uint32_t load(uint32_t at, unsigned size, uint32_t length) {',
            'if (size == 1 && at - %uu < length) return buffer[at - %uu];' % (DATA, DATA),
            'if (size == 4 && at - %uu < %uu && at %% 4 == 0) return words[(at - %uu) / 4];'
            % (TABLE, 4 * len(words), TABLE),
            'puts("a load that the claim does not allow"); exit(2); }']
    for side in ('left', 'right'):
        for w in layout(claim[side])[0]:
            assert w & 127 in (0x63, 0x23) or (w >> 7) & 31 in (0, 5, 6, 7, *range(10, 18), *range(28, 32))
        code.append(translate(claim[side], side, memory=True))
    code += ['int main(void) {',
             'for (uint32_t length = 0; length <= %d; ++length)' % data['bytes'],
             'for (uint64_t i = 0; i < UINT64_C(1) << (8 * length); ++i) {',
             'for (int b = 0; b < 4; ++b) buffer[b] = (uint8_t)(i >> (8 * b));',
             'if (left(%uu, length, %uu) != right(%uu, length, %uu)) {' % (DATA, TABLE, DATA, TABLE),
             'printf("%s: DIFFERENT at length %%u, bytes %%08llx\\n", length, (unsigned long long)i); return 1; } }' % name,
             'puts("%s: all buffers of 0 to %d bytes agree"); return 0; }' % (name, data['bytes'])]
    run(code)


def run(code):
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp)/'check.c', Path(tmp)/'check'
        src.write_text('\n'.join(code))
        subprocess.run(['cc', '-O3', '-std=c99', str(src), '-o', str(exe)], check=True)
        subprocess.run([str(exe)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names', nargs='*')
    args = parser.parse_args()
    unknown = set(args.names) - set(CASES) - set(BUFFERS)
    if unknown:
        parser.error('unknown example: ' + ', '.join(sorted(unknown)))
    for name in args.names or BUFFERS:
        if name in BUFFERS:
            buffers(name)
    cases = [name for name in args.names or CASES if name in CASES]
    if not cases:
        return
    code = ['#include <stdint.h>', '#include <stdio.h>',
            'static inline uint32_t asr(uint32_t x, unsigned n) {return n ? ((x >> n) | ((0u - (x >> 31)) << (32-n))) : x;}',
            'volatile uint32_t input;']
    inputs = []
    for i, name in enumerate(cases):
        claim = json.loads((ROOT/name/'claim.json').read_text())
        assert claim['mayDiffer'] == ['t0-t6']
        inputs.append(allowed(claim))
        for side in ('left', 'right'):
            # These claims write only a0 and ignored temporaries.
            for w in layout(claim[side])[0]:
                assert w & 127 == 0x63 or (w >> 7) & 31 in (0, 5, 6, 7, 10, 28, 29, 30, 31)
            code.append(translate(claim[side], '{}{}'.format(side, i)))
    code.append('int main(void) { uint32_t diff[%d] = {0};' % len(cases))
    most = max(2**32 if values.start < 0 else values.stop for values in inputs)
    code.append('for (uint64_t i=0; i<UINT64_C(%d); ++i) { input=(uint32_t)i; uint32_t x=input;' % most)
    for i, values in enumerate(inputs):
        if values.start < 0:
            guard = 'if ((uint32_t)(x + UINT32_C({})) < UINT32_C({})) '.format(-values.start, len(values))
        else:
            guard = '' if values.stop == most else 'if (i < UINT64_C({})) '.format(values.stop)
        guard += '' if values.step == 1 else 'if (i % {} == 0) '.format(values.step)
        code.append(guard + 'diff[{0}] |= left{0}(x) ^ right{0}(x);'.format(i))
    code.append('} int failed=0;')
    for i, (name, values) in enumerate(zip(cases, inputs)):
        count = len(values)
        agree = 'all {} inputs agree'.format(count if count == 2**32 else '{} allowed'.format(count))
        code.append('printf("{}: %s\\n", diff[{}] ? "DIFFERENT" : "{}"); failed |= diff[{}] != 0;'.format(name, i, agree, i))
    code.append('return failed; }')
    run(code)


if __name__ == '__main__':
    main()
