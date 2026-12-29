# arm-add-64

A 64-bit number lies in two registers. `adds` adds the lower halves and sets C if the sum does not fit, and
`adcs` adds the upper halves and C. Both sides leave the sum of `r1:r0` and `r3:r2` in `r1:r0`; the second
adds into `r3:r2` and then moves the result. Both sequences were written for this example and are licensed
under Apache-2.0.

The source is Armv6-M assembly built with GNU as for Cortex-M0. The claim compares all registers except r2
and r3, and does not compare flags. It assumes an odd `lr`. See `expected.json` for independent evidence.
