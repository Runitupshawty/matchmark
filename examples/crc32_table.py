#!/usr/bin/env python3
"""The table for CRC-32, computed from its definition, for the examples that look words up in it.

  python3 examples/crc32_table.py           check the table in each claim of these examples
  python3 examples/crc32_table.py --write   write the table into these claims

Word i of the table is what eight steps of the CRC with the reflected polynomial 0xedb88320 make of i.
The words are also checked against zlib.crc32, which is another implementation.
"""
import json
from pathlib import Path
import sys
import zlib

ROOT = Path(__file__).resolve().parent
# the examples whose claim holds the table, and the words in which each differs from it on purpose
CLAIMS = {'crc32-table': {}, 'crc32-table-wrong': {128: 0xedb88321}}


def table():
    words = []
    for index in range(256):
        value = index
        for _ in range(8):
            value = value >> 1 ^ (0xedb88320 if value & 1 else 0)
        words.append(value)
    for byte in range(256):
        # zlib starts with all bits set and complements the result
        expected = zlib.crc32(bytes([byte])) ^ 0xffffffff
        assert words[byte ^ 0xff] ^ 0x00ffffff == expected, byte
    return words


def main():
    write = sys.argv[1:] == ['--write']
    if sys.argv[1:] and not write:
        sys.exit(__doc__)
    words, wrong = table(), 0
    for name, changed in CLAIMS.items():
        path = ROOT / name / 'claim.json'
        claim = json.loads(path.read_text())
        part = next(part for part in claim['memory'] if part['name'] == 'table')
        holds = [f'0x{changed.get(i, word):08x}' for i, word in enumerate(words)]
        if write:
            part['holds'] = holds
            path.write_text(json.dumps(claim, indent=2) + '\n')
        elif part['holds'] != holds:
            print(f'{name}: the table in the claim is not the expected one')
            wrong += 1
    print(f'{len(CLAIMS)} tables {"written" if write else "checked"}, {wrong} wrong')
    return 1 if wrong else 0


if __name__ == '__main__':
    sys.exit(main())
