# count-quoted-escape

The function of [count-quoted](../count-quoted/), with a mistake on the right: there a quote ends the string also
behind a backslash. For the bytes `"\"` and two zeros, the left counts three characters and the right none.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-Os` for the left and `-O2` for the right. The claim
ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
