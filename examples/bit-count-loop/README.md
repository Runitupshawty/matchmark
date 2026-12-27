# bit-count-loop

Count set bits. The left side looks at one bit in each of 32 rounds. The right side is the left one of [bit-count](../bit-count/), with parallel masks and no loop. The loop was written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
