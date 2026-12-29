# arm-larger-swapped

Both sides return the larger of two signed numbers with a branch. The left side compares the first number with the second and branches with `bge`, the right side compares the second with the first and branches with `blt`. They take different ways when the numbers are equal, and then either one is the result. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
