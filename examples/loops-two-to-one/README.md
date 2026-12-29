# loops-two-to-one

Sum `a1` words from the address in `a0`, for an even `a1`. The left side adds one word in each round. The right side adds two, as a compiler or a programmer writes it to save branches. Two rounds on the left go with one on the right, and a connecting statement found from test runs says what is true each time both are at the start of their loops. The loops were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim names the words at `a0` as memory that the code may read, assumes `a0` is a multiple of 4 and `a1` is a multiple of 2 below `0x40000000`, and compares all registers except `a1` through `a6`. Without the condition that `a1` is even, the right side would run past the end for an odd length. See `expected.json` for the independent evidence.
