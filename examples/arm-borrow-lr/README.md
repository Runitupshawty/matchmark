# arm-borrow-lr

Code that keeps the return address in r8 while it uses lr for a sum returns to the same place with the same sum. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers but r8, which holds the return address on the left, and not the flags, which neither side changes. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
