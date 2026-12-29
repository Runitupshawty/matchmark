# loops-in-step-sub

The pair of [loops-in-step](../loops-in-step/) with one change: the right side subtracts each word instead of adding it. The two sides agree when there are no words or every word is zero, and differ for one word that is not zero.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim is the one of loops-in-step. See `expected.json` for the independent evidence.
