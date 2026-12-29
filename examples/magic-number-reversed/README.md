# magic-number-reversed

Does a header start with the four bytes `7f 45 4c 46`, the mark of an ELF file? The left side compares one byte after another. The right side compares all four as one word, but with `0x7f454c46`, where the first byte of the header is the highest one. Both were written for this example.

RV32I loads the lowest byte of a word first, so the right side looks for `46 4c 45 7f`. For all but two of the 2^32 headers both sides answer 0. [magic-number](../magic-number/) has the right word.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, both with `-O2`. The claim ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
