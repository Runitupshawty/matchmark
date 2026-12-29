# call-as-a-jump

`return g(x + x);` as a call and as a jump. It was written for this example.

The left side makes a stack frame for its return address, calls `g` and returns. The right side has nothing left to
do after the call, so it jumps to `g`, and `g` returns to the caller of `f`. Compilers call this a tail call.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls): `f` gets `a0` and returns `a0`, and `g` is
only named, with the same register for its argument and its answer.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O2 -fno-optimize-sibling-calls` on the left and `-O2` on the
right, and linked with `f` at `0x1000` on the left and `0x2000` on the right, and `g` at `0x3000` and `0x4000`. See
`expected.json` for the independent evidence.
