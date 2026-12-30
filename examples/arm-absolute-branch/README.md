# arm-absolute-branch

The left side negates a number if it is negative, and branches around that otherwise. The right side has no branch: it adds the sign, 0 or -1, and then exclusive or with it turns all bits around or none. Both keep 0x80000000 as it is. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r1` and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
