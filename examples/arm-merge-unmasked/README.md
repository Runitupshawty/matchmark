# arm-merge-unmasked

The left code joins the bits of the first number outside a mask with the bits of the second number under it. The right code forgets to cut the second number down to the mask. It goes wrong when that number has a bit outside the mask that the first number does not have. The inputs are `r0` (first number), `r1` (second number), and `r2` (mask). Both sequences were written for this example.

The Armv6-M assembly is built with GNU as. The claim compares all registers except `r1`, and not the flags. It assumes an odd `lr` for the return. See `expected.json` for independent evidence.
