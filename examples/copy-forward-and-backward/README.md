# copy-forward-and-backward

Copy the ten words from `a1` on to the place that `a0` points to. The left side goes from the first to the last with two pointers, the right side from the last to the first with an index. Both were written for this example.

If the two places overlap, the order matters. The claim says with an `apart` condition that they do not.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
