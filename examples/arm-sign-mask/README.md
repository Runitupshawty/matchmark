# arm-sign-mask

Arithmetic shift makes the same sign mask as a logical shift and negation. Both sequences are written for this example.

The Armv6-M assembly is built with GNU as. The claim compares all registers,
and assumes an odd `lr` for the return. See `expected.json` for independent evidence.
