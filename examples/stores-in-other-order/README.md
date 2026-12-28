# stores-in-other-order

The left side stores 1 at `a0` and then 2 at `a1`. The right side does the second store first. If both registers
hold the same address, the later store decides what is there at the end. Both sides were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all
registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
