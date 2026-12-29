# table-lookup

Load `table[i & 15]` from a table of 16 words at `a0`, with `i` in `a1`. The left side takes the lowest four bits of `i` and multiplies them by four. The right side multiplies first and takes the bits then. Both were written for this example.

Which word is loaded depends on the input. The claim names the 64 bytes of the table and says nothing about the numbers in them. [table-wrong-element](../table-wrong-element/) is the same claim with another word on the right.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6` and `a1` through `a7`, and all of memory. See `expected.json` for the independent evidence.
