# sum-forward-backward

Add up `a1` words from the address in `a0`. The left side counts from the first word up, the right side from the last word down, so no sum on the way is the same. The proof says that after `k` rounds the left side has the sum of the first `k` words and the right side that of the last `k`. With all rounds done, both are the sum of all words. [sum-forward-and-backward](../sum-forward-and-backward/) is the same for ten words, without a statement about the loops. The loops were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim names the words at `a0` as memory that the code may read, assumes `a0` is a multiple of 4 and `a1` is below `0x40000000`, and compares all registers except `a1` through `a5`. See `expected.json` for the independent evidence.
