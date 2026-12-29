# loops-in-step

Sum `a1` words from the address in `a0`. The left side counts the words with `a3` and reads the word at `a0 + 4*a3`. The right side moves `a0` itself by 4 until it reaches the end. The number of rounds has no limit that a search through runs can reach, so the proof follows both loops round by round with a connecting statement found from test runs. The loops were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim names the words at `a0` as memory that the code may read, assumes `a0` is a multiple of 4 and `a1` is below `0x40000000`, and compares all registers except `a2` through `a5`. See `expected.json` for the independent evidence.
