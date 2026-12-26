# c-versus-assembly

Hand-written assembly against compiled C. The function computes `(x ^ y) + (x & y)` modulo 2^32. Both versions were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and the assembler defaults for the right. The claim ignores argument and temporary register clobbers.
