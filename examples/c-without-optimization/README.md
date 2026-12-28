# c-without-optimization

The same C function without and with optimization. It reverses the order of the lowest eight bits. Without optimization, all variables are in memory, also the one that counts the rounds, and two registers are saved on the stack. Both versions were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O0` for the left and `-O2` for the right. The claim lets the code use the 48 bytes below `sp` and does not compare what is left there. It ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
