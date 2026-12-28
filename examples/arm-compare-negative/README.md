# arm-compare-negative

Comparing a number differs from adding its negative in the carry or overflow flag. C differs for zero;
V differs for 0x80000000. Both sequences are written for this example.

The Armv6-M assembly is built with GNU as. The claim compares flags and registers except `r2`,
and assumes an odd `lr` for the return. See `expected.json` for independent evidence.
