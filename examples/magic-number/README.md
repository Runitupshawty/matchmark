# magic-number

Does a header start with the four bytes `7f 45 4c 46`, the mark of an ELF file? The left side compares one byte after another and stops at the first wrong one. The right side compares all four as one word. Both were written for this example.

RV32I loads the lowest byte of a word first, so the word is `0x464c457f`. [magic-number-reversed](../magic-number-reversed/) has the bytes in the other order.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, both with `-O2`. The claim ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
