# sum-forward-and-backward

Add up the ten words from `a0` on. The left side goes from the first to the last, the right side from the last to the first. So the two sides add the same numbers in another order. Both were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
