# largest-byte

The largest of the five signed bytes from `from` on, the same C function at two optimization levels. It was written for this example.

With `-O1` the code gets into the loop in the middle, and the two ways through the `if` go back separately. With `-O2` they meet before the end of the loop.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
