# copy-until-byte

Copies bytes up to the first one with a given value, and at most `a3` of them, like the function `memccpy` of some C
libraries. The value is an `int`. The left side cuts it to a byte before it compares, as [OpenBSD][] does, and the right
side compares all 32 bits, as [diet libc][] does. Both sides were written for this example.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, with `-Os` for the left and `-O2` for the right. The claim covers
up to eight bytes and two places without common bytes. It ignores argument and temporary register clobbers, except for
`a0`. See `expected.json` for the independent evidence.

[OpenBSD]: https://github.com/mattulbrich/llreve/blob/68cb958c1c02177fa0db1965a8afd879a97c2fc4/reve/examples/libc/memccpy_1_2.c
[diet libc]: https://github.com/mattulbrich/llreve/blob/68cb958c1c02177fa0db1965a8afd879a97c2fc4/reve/examples/libc/memccpy_1_1.c
