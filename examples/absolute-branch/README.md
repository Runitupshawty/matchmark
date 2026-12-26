# absolute-branch

Absolute value with a branch against one without. Both sequences were written for this example. The right one is the left one of [absolute](../absolute/).

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
