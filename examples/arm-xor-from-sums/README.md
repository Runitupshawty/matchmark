# arm-xor-from-sums

Both arithmetic expressions calculate the exclusive-or of the inputs. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers except `r1`, `r2` and `r3`, and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
