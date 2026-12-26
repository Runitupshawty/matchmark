# c-optimization-levels

The same C function at two optimization levels counts the one bits in a 32-bit number, using parallel masks. Both versions were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim ignores argument and temporary register clobbers.
