# arm-double

Doubling by addition and by shifting differs in the overflow flag. Both sequences are written for this example.

The Armv6-M assembly is built with GNU as. The claim compares all registers and flags,
and assumes an odd `lr` for the return. See `expected.json` for independent evidence.
