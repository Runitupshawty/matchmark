# arm-swap-signed-halfword

Reversing a signed halfword matches reversing the whole word and shifting it down with its sign. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers, and not the flags: `asrs` sets them and `revsh` does not. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
