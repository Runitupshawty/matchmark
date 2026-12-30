# arm-byte-sum-unrolled

Both sides add up the four bytes of a word. The left side does it in a loop of four rounds, the right side has the rounds written out one after the other, without the sum with zero in the first and without the mask in the last. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r1` to `r3` and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
