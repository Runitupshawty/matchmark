# read-before-call

Return the word behind a pointer after a call of `g()`, or read it before the call and return what was read. Both
were written for this example. `g` gets no pointer, but it can change memory outside of the stack, and the word may
be there.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls): `f` gets the 4 bytes at `a0` to read and
returns `a0`, and `g` is only named, with no arguments and no results. If `g` writes another number to the word, the
left side returns the new one and the right side the old one.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O2`, and linked with `f` at `0x1000` on the left and `0x2000`
on the right, and `g` at `0x3000` and `0x4000`. See `expected.json` for the independent evidence.
