# arm-average

The direct sum can overflow before the shift, unlike the split calculation. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r1`, `r2`, `r3` and `r7`, and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
