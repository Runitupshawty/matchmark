# compressed-stale-branch

An instruction was shortened to 16 bits, but the branch over it still skips four bytes. So on the right it
skips the next instruction as well. The two sides differ for one input only: zero gives 3 on the left and 0
on the right.

Both sequences were written for this example. The source is RV32IC assembly, assembled with GCC 16.2.0 using `-march=rv32ic -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
