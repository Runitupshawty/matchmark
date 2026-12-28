# digit-range

Whether a character is a digit from 1 to 9. The left test has no lower limit, so it also accepts `0` and every character
before it.

Both tests are from the function `strverscmp` in the C library picolibc, before and after
[the fix of this bug](https://github.com/picolibc/picolibc/commit/5cd1da19cb32303fc8ddce9e3b7faa37c38007aa). With the
left one, `strverscmp("000", "00")` returns a number above zero instead of one below zero. picolibc's function comes
from musl, whose test does not have this bug. Copyright © 2005-2014 Rich Felker, et al., MIT licence.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32 -O2`. The claim says that `a0` is below 256, because the caller
extends an `unsigned char` with zeros. It compares all registers except `t0` through `t6`. See `expected.json` for the
independent evidence.
