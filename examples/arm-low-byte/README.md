# arm-low-byte

Masking to a byte matches moving it to the top and shifting it back. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r7`, and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
