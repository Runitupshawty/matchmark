# crc32-table-wrong

[crc32-table](../crc32-table/) with one wrong word: word 128 of the table is `0xedb88321` instead of `0xedb88320`.
The code is the same. The table was written for this example.

Only a buffer whose CRC reads this word shows the difference. For a buffer of one byte, that is the byte `0x7f`.

The source is C, compiled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32 -O2`. The claim compares all registers except
`t0` through `t6` and `a1` through `a7`, and all of memory. See `expected.json` for the independent evidence.
