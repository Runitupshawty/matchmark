# crc32-loop

The CRC-32 of the four bytes in `a0`, the lowest first, one bit at a time. The left side has a loop with 32 rounds. The right side is the same loop unrolled, so it has no counter. Both were written for this example. For 24 inputs, both sides gave the same as `zlib.crc32` in Python.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
