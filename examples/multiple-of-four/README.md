# multiple-of-four

The lowest two bits of a multiple of 4 are zero. The left side takes these two bits of `a0`, the right side returns 0. Both sequences were written for this example.

The claim says that `a0` is a multiple of 4, as the address of a 32-bit number is. Without this condition the answer is `different`: for 1 the left side returns 1. Such a condition needs [format 2](../../docs/claim-file.md#memory) of the claim file.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
