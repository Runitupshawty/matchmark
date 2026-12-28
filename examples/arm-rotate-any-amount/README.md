# arm-rotate-any-amount

The shift combination differs from a rotation when the amount is 33.
Both sequences were written for this example and are licensed under Apache-2.0.

The source is Armv6-M assembly built with GNU as for Cortex-M0. The claim compares all registers except
r2 and r3, and does not compare flags. It assumes an odd lr. See `expected.json` for independent evidence.
