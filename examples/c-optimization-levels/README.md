# c-optimization-levels

The same C function at two optimization levels. The function computes `(x ^ y) + (x & y)` modulo 2^32. Both versions were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim ignores argument and temporary register clobbers.
