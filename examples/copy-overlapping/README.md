# copy-overlapping

The code of [copy-four-words](../copy-four-words/), with a claim that does not say that the two places are apart. If `a0` points to one of the last three words that are copied, the left side changes that word before it loads it. Both sides were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
