# sum-nine-of-ten

Add up the ten words from `a0` on, as in [sum-ten-words](../sum-ten-words/). The right side leaves out the last
word. Both were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-Os` for the left and `-O2` for the right. The claim ignores
argument and temporary register clobbers, except for `a0`. See
`expected.json` for the independent evidence.
