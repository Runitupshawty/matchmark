# arm-subtract-zero

Subtracting a number differs in flags from adding its negation. Both sequences were written for this
example.

The Armv6-M assembly is built with GNU as. The claim compares all flags and registers except `r1`,
and assumes an odd `lr` for the return. See `expected.json` for independent evidence.
