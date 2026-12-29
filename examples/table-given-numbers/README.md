# table-given-numbers

The left side loads `table[i & 3]` from a table of four words at `a0`, with `i` in `a1`. The right side gives `i & 3`
itself. The claim says what the table holds: 0, 1, 2 and 4. Both were written for this example.

The results differ only for the last word, which is one too large. With 0, 1, 2 and 3 in the table both sides
would give the same result; a proof of that needs the numbers in the table, and Matchmark's search for proofs leaves
them out, so it answers `unknown` for that claim.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all
registers except `t0` through `t6` and `a1` through `a7`, and all of memory. See `expected.json` for the independent
evidence.
