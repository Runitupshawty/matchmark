# count-characters

Counts the characters of a text in UTF-8 in the six bytes from `text` on, the same C function at two optimization
levels. The first byte of a character says how many bytes it has. The function was written for this example.

Both sides go on by two bytes or three without a branch: `sltu` compares the first byte with 223, and `add` adds the
result, 0 or 1, to the index.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim
ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
