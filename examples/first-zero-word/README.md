# first-zero-word

How many of the ten words from `a0` on come before the first zero. Both loops end early, after a number of rounds
that depends on what is in memory. The left side has one condition for its loop, and the right side returns from the
middle of it. Both were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-Os` for the left and `-O2` for the right. The claim ignores
argument and temporary register clobbers, except for `a0`. See
`expected.json` for the independent evidence.
