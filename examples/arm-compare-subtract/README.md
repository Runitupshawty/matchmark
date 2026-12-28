# arm-compare-subtract

Comparison sets the same flags as subtraction. Both sequences are written for this example.

The Armv6-M assembly is built with GNU as. The claim compares flags and registers except `r2`,
and assumes an odd `lr` for the return. See `expected.json` for independent evidence.
