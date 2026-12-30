# loops-behind-a-check

Sum `a1` words from the address in `a0`: the same C loop at two optimization levels. GCC turns `while (i < count)` into a check in front of the loop, which returns 0 if there are no words, and a loop with the test at its end. So a run without words never gets to the loop. The proof has a lemma of its own for that run, and a connecting statement that starts after the first round for the others. The source was written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-O1` for the left and `-O2` for the right. The claim names the words at `a0` as memory that the code may read, assumes `a0` is a multiple of 4 and `a1` is below `0x40000000`, and compares all registers except `a1` through `a5`. See `expected.json` for the independent evidence.
