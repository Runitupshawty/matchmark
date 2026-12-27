# arm-shift-amount

Arm uses the low eight bits of the shift amount, so masking it to five bits changes some results. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r1` and `r7`, and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
