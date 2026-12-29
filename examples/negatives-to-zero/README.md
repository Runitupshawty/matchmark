# negatives-to-zero

Write 0 over each negative word of a buffer of `a1` words at `a0`: the same C loop at two optimization levels. Each side has a branch in its loop, which skips the store. GCC orders the two loops differently: the left side enters its loop by a jump to the load and has the store in front of it, and the right side has the store behind the load. The proof says that both sides have the same memory at the end of each round. The source was written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim names 16384 bytes from `a0` as memory that the code may read and write, assumes `a0` is a multiple of 4 and `a1` is below `0x1000`, and compares all registers except `a0` through `a7`. See `expected.json` for the independent evidence.
