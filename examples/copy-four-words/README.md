# copy-four-words

Copy the four words from `a1` on to the place that `a0` points to. The left side copies one word after another. The right side loads all four before it stores the first. Both were written for this example.

The two sides do the same only if the two places have no byte in common, and the claim says so with an `apart` condition. [copy-overlapping](../copy-overlapping/) is the same claim without it.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
