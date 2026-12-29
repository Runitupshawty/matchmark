# call-too-many

Call `g(x)` once and double what it returns, or call it twice and add the two answers. Both were written for this
example. A compiler may only merge the two calls if it knows that `g` answers the same each time and does nothing
else, and nothing tells it that here.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls): `f` gets `a0` and returns `a0`, and `g` is
only named, with the same register for its argument and its answer. The left side returns after the first call,
where the right side calls `g` a second time, so the answer is `different` for every input.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O2`, and linked with `f` at `0x1000` on the left and `0x2000`
on the right, and `g` at `0x3000` and `0x4000`. See `expected.json` for the independent evidence.
