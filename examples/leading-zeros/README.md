# leading-zeros

Count the zeros before the first one bit. The left side shifts the word right until nothing is left, so the number of rounds depends on the input: from none to 32. The right side has no loop. It asks five times whether the upper half of what is left is zero. Both were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
