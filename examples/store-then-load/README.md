# store-then-load

Store a number to `buffer[i]` and return `buffer[j]`, for a buffer of 16 words. The left side does it in this order. The right side loads first, and returns the stored number instead if `i` is `j`. Both were written for this example.

The claim says that both indexes are below 16, so all bytes are in the buffer. It compares the buffer at the end too.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O2`. The claim ignores argument and temporary register clobbers, except for `a0`. See `expected.json` for the independent evidence.
