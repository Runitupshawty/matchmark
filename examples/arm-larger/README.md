# arm-larger

Both sides return the larger of two numbers with a branch. The left side compares them as signed numbers (`bge`) and the right side as unsigned numbers (`bcs`), so the results differ when exactly one of them has its top bit set. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
