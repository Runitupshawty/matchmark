# arm-clear

Subtracting a value from itself and loading zero both clear r0; flags are not compared. Both sequences were written for this example.

The source is Armv6-M assembly, assembled with GNU as 2.47 using `-mcpu=cortex-m0 -mthumb`. The claim compares all registers and not the flags. It assumes an odd `lr`, because `bx lr` returns only then. See `expected.json` for the independent evidence.
