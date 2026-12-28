# clear-nine-of-ten

The left side sets the ten words from `a0` on to zero, as in [clear-ten-words](../clear-ten-words/). The right side stops one word early. Both were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
