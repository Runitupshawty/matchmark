# count-quoted

Counts the characters between quotes in the five bytes from `text` on, the same C function at two optimization levels.
A backslash between quotes takes the next character along, so a quote behind it does not end the string. The function
was written for this example.

With `-O2` the code reads the character behind a backslash in the same round, so a round goes on by one byte or by two.
With `-O1` each round goes on by one byte.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim
ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
