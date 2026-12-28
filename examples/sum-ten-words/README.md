# sum-ten-words

Add up the ten words from `a0` on. The left side counts from 0 to 10 and computes each address from that number. The right side moves a pointer. Both were written for this example.

The source is RV32I assembly, assembled with GCC 16.2.0 using `-march=rv32i -mabi=ilp32`. The claim compares all registers except `t0` through `t6`, and all of memory. See `expected.json` for the independent evidence.
