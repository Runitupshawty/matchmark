# count-characters-limit

The function of [count-characters](../count-characters/), with a mistake on the right: `c <= 0xe0` instead of
`c < 0xe0`. So a character whose first byte is `0xe0` has two bytes there, and not three.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-Os` for the left and `-O2` for the right. The claim
ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
