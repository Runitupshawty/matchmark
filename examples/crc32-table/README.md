# crc32-table

The CRC-32 of a buffer at `a0` with `a1` bytes. The left side takes one bit at a time. The right side takes one byte
at a time and looks up a word in a table of 256 words at `a2`. The claim says what the table holds. Both were written
for this example. `python3 examples/crc32_table.py` computes the words from the definition of CRC-32 and checks them
against `zlib.crc32` in Python.

The buffer is limited: the claim allows 0 to 4 bytes (`a1` below 5).

The source is C, compiled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32 -O2`. The claim compares all registers except
`t0` through `t6` and `a1` through `a7`, and all of memory.

The results are the same, and Matchmark answers `unknown`: the proof about lookups among 256 words is too large for
the search ([cheaper lookups in large tables](../../tasks/large-table-lookups.md)).
The check of the examples asks with `--seconds 30` (`seconds` in `expected.json`): with 120 seconds, Lean takes more
than 20 GB of memory before the answer is `unknown`.

[crc32-table-wrong](../crc32-table-wrong/) is the same claim with one wrong word in the table. See `expected.json`
for the independent evidence.
