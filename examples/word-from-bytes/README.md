# word-from-bytes

Load a word whose lowest byte comes first. The left side loads its four bytes and puts them together, as C code does if it does not know that the address is a multiple of 4. The right side is a single load. Both were written for this example.

The two sides do the same if the address is a multiple of 4. A load of a word from another address is not covered by the model, so there is no verdict without this condition.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, both with `-O2`. The claim ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
