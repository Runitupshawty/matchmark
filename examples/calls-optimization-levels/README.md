# calls-optimization-levels

One C function with three calls, compiled without optimization and with it. It was written for this example.

At `-O0` each number has a place in the stack frame, `s0` holds the address of the frame, and every calculation
loads its numbers again. At `-O2` the numbers that are needed after a call are in `s0`, in `s1` and in one place of a
smaller frame. Both sides call `g(x + y)`, `g(x - y)` and `h` with the two answers, in this order.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls): `f` gets `a0` and `a1` and returns `a0`. `g`
and `h` are only named, so the answer holds for all functions that meet their descriptions.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O0` on the left and `-O2` on the right, and linked with `f` at
`0x1000` on the left and `0x2000` on the right, `g` at `0x3000` and `0x4000`, and `h` at `0x3100` and `0x4100`. See
`expected.json` for the independent evidence.
