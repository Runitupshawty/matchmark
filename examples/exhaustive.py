#!/usr/bin/env python3
"""Exhaustively check one-input equivalences natively; requires a C compiler.

Translate the actual RV32I words into C unsigned-word operations, then execute
all 2^32 values. This can take a long time. Multi-input and difference evidence
is in evidence.py. Arithmetic right shift is expressed without signed C overflow.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CASES = ['assumed-nonnegative', 'absolute', 'absolute-branch', 'bit-count', 'bit-count-loop', 'byte-swap',
         'clear-low-bit', 'complement', 'crc32-loop', 'double', 'early-return', 'isolate-low-bit',
         'leading-zeros', 'negate', 'nonzero', 'round-power-two', 'same-branch', 'sign', 'zero']


def branch_offset(w):
    offset = (((w >> 31) & 1) << 12 | ((w >> 7) & 1) << 11 |
              ((w >> 25) & 63) << 5 | ((w >> 8) & 15) << 1)
    if offset % 4:
        raise ValueError(f'unsupported instruction 0x{w:08x}: unaligned branch or jump')
    return offset - (8192 if offset & 4096 else 0)


def jump_offset(w):
    offset = (((w >> 31) & 1) << 20 | ((w >> 12) & 255) << 12 |
              ((w >> 20) & 1) << 11 | ((w >> 21) & 1023) << 1)
    if offset % 4:
        raise ValueError(f'unsupported instruction 0x{w:08x}: unaligned branch or jump')
    return offset - (1 << 21 if offset & (1 << 20) else 0)


def test(f, x, y):
    signed = '({} ^ 0x80000000u)'
    if f in (4, 5):
        x, y = signed.format(x), signed.format(y)
    return '{} {} {}'.format(x, {0: '==', 1: '!=', 4: '<', 5: '>=', 6: '<', 7: '>='}[f], y)


def validate(w, multiply=False):
    """Accept only fully specified encodings used by the interpreters."""
    op, rd, f, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, w >> 25
    valid = (w == 0x8067 or op == 0x37 or
             (op == 0x63 and f in (0, 1, 4, 5, 6, 7)) or
             (op == 0x6f and rd == 0) or
             (op == 0x33 and (f7 == 0 or (f7 == 32 and f in (0, 5)) or
                              (multiply and f7 == 1))) or
             (op == 0x13 and (f not in (1, 5) or f7 == 0 or (f == 5 and f7 == 32))))
    if not valid:
        raise ValueError(f'unsupported instruction 0x{w:08x}')


def translate(words, name):
    lines = ['static inline uint32_t {}(uint32_t x) {{'.format(name),
             'uint32_t r[32] = {0}; r[10] = x;']
    for index, word in enumerate(words):
        w = int(word, 16)
        validate(w)
        lines.append('L{}: ;'.format(index))
        if w == 0x8067:
            lines.append('return r[10];')
            continue
        op, d, f, a, b, f7 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25
        x = 'r[{}]'.format(a)
        if op == 0x63:
            condition = test(f, x, 'r[{}]'.format(b))
            lines.append('if ({}) goto L{};'.format(condition, index + branch_offset(w) // 4))
            continue
        if op == 0x6f and d == 0:
            lines.append('goto L{};'.format(index + jump_offset(w) // 4))
            continue
        y = 'r[{}]'.format(b) if op == 0x33 else '{}u'.format(((w >> 20) | (0xfffff000 if w & 0x80000000 else 0)))
        if op == 0x37:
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names', nargs='*')
    args = parser.parse_args()
    unknown = set(args.names) - set(CASES)
    if unknown:
        parser.error('unknown example: ' + ', '.join(sorted(unknown)))
    cases = args.names or CASES
    code = ['#include <stdint.h>', '#include <stdio.h>',
            'static inline uint32_t asr(uint32_t x, unsigned n) {return n ? ((x >> n) | ((0u - (x >> 31)) << (32-n))) : x;}',
            'volatile uint32_t input;']
    for i, name in enumerate(cases):
        claim = json.loads((ROOT/name/'claim.json').read_text())
        assert claim['mayDiffer'] == ['t0-t6'] and (not claim.get('assume') or name == 'assumed-nonnegative')
        for side in ('left', 'right'):
            # These claims write only a0 and ignored temporaries.
            for w in (int(word, 16) for word in claim[side]):
                assert w & 127 == 0x63 or (w >> 7) & 31 in (0, 5, 6, 7, 10, 28, 29, 30, 31)
            code.append(translate(claim[side], '{}{}'.format(side, i)))
    code.append('int main(void) { uint32_t diff[%d] = {0};' % len(cases))
    code.append('for (uint64_t i=0; i<UINT64_C(4294967296); ++i) { input=(uint32_t)i; uint32_t x=input;')
    for i, name in enumerate(cases):
        code.append(('if (x < 0x80000000u) ' if name == 'assumed-nonnegative' else '') + 'diff[{0}] |= left{0}(x) ^ right{0}(x);'.format(i))
    code.append('} int failed=0;')
    for i, name in enumerate(cases):
        code.append('printf("{}: %s\\n", diff[{}] ? "DIFFERENT" : "all 4294967296 inputs agree"); failed |= diff[{}] != 0;'.format(name, i, i))
    code.append('return failed; }')
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp)/'check.c', Path(tmp)/'check'
        src.write_text('\n'.join(code))
        subprocess.run(['cc', '-O3', '-std=c99', str(src), '-o', str(exe)], check=True)
        subprocess.run([str(exe)], check=True)


if __name__ == '__main__':
    main()
