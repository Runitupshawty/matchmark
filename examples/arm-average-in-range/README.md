# arm-average-in-range

When both inputs are below 2^31 their sum cannot overflow; the split calculation keeps the odd-bit carry. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r1`, `r2`, `r3` and `r7`, and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. It also assumes `r0` below 2^31 and `r1` below 2^31. See `expected.json` for the independent evidence.
