# compressed-bit-count

Count the one bits of a byte in a loop, with 32-bit instructions only and with 16-bit ones where they exist.

Both sides have the same source. On the left, `.option norvc` tells the assembler to write no 16-bit
instructions. On the right, only `andi` has 32 bits, because its 16-bit form writes to the register that it
reads. So the branch at the end of a round goes back 12 bytes on the left and 8 on the right.

The source was written for this example. It is RV32IC assembly, assembled with GCC 16.2.0 using `-march=rv32ic -mabi=ilp32`. The claim compares all registers except `t0` through `t6`. See `expected.json` for the independent evidence.
