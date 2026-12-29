# copy-bytes-and-words

Copy 16 bytes from `from` to `to`. The left side copies them one by one, the right side as four words. Both were written for this example.

The two sides do the same if both addresses are multiples of 4 and the two places have no byte in common. The claim has these conditions.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, both with `-O2`. The claim ignores argument and temporary register clobbers, and compares all of memory. See `expected.json` for the independent evidence.
