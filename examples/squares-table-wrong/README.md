# squares-table-wrong

The same code as [squares-table](../squares-table/), but the claim gives 122 in place of 121 for the word with index
11. The results differ when the index is 11: the left side gives 122 and the right side 121. Matchmark's answer
names an input with 11 in `a1`.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all
registers except `t0` through `t6` and `a1` through `a7`, and all of memory. See `expected.json` for the independent
evidence.
