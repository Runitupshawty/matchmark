# arm-merge-under-mask

Two bitwise expressions merge bits from a second number under a mask. The inputs are `r0` (first number), `r1` (second number), and `r2` (mask). Both sequences were written for this example.

The Armv6-M assembly is built with GNU as. The claim compares all registers except `r1`, and not the flags. It assumes an odd `lr` for the return. See `expected.json` for independent evidence.
