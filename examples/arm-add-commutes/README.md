# arm-add-commutes

Addition produces the same value and flags when its inputs are swapped. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers and the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
