# reverse-four-words

The same C function without and with optimization. It copies four words in reverse order. `restrict` in the source promises that the two places do not overlap, so the optimized code loads all four words before it stores the first. Without optimization, both pointers and the variable that counts the rounds are on the stack. Both versions were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O0` for the left and `-O2` for the right. The claim lets the code use the 48 bytes below `sp` and does not compare what is left there. Three `apart` conditions say that these bytes and the two places have none in common. The claim ignores argument and temporary register clobbers, except for `a0`. See `expected.json` for the independent evidence.
