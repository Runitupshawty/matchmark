# table-wrong-element

The left side loads `table[i & 15]` from a table of 16 words at `a0`, with `i` in `a1`. The right side loads `table[(i + 1) & 15]`. Both were written for this example.

The results differ as soon as two words of the table do that are one behind the other. [table-lookup](../table-lookup/) is the same claim with the same word on both sides.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6` and `a1` through `a7`, and all of memory. See `expected.json` for the independent evidence.
