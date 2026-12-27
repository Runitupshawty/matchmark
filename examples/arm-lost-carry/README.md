# arm-lost-carry

Both add three, but the last addition can report a different carry or signed overflow. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r7`, and also the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
