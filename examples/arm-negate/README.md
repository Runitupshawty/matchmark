# arm-negate

Negation agrees with complement plus one, including the flags. Both sequences were written for this
example.

The Armv6-M assembly is built with GNU as. The claim compares all flags and registers, and assumes
an odd `lr` for the return. See `expected.json` for independent evidence.
