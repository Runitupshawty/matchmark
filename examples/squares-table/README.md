# squares-table

The left side loads `table[i & 15]` from a table of sixteen words at `a0`, with `i` in `a1`. The right side
calculates the square of `i & 15` without a table: for each of the four bits of the index that is set, it adds the
index shifted by that bit's place. The claim says what the table holds: the squares of 0 to 15. Both were written for
this example.

The results are the same for every input in which the table holds these numbers. A proof of that starts each word
of the table as its given number, so the load chooses between sixteen constants with the four bits of the index.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all
registers except `t0` through `t6` and `a1` through `a7`, and all of memory. See `expected.json` for the independent
evidence.
