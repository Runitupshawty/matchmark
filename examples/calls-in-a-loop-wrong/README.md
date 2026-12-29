# calls-in-a-loop-wrong

The loop of [calls-in-a-loop](../calls-in-a-loop/), with at most ten calls of `ready` on the left and at most nine on
the right. It was written for this example.

The two sides do the same as soon as one of the first nine calls answers something else than 0. If all nine answer 0,
the left side calls `ready` once more, and the right side returns.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls): `tries` gets `a0` and returns `a0`. `ready` is
only named, so the answer holds for all functions that meet its description.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O0` on the left and `-O2` on the right, and linked with `tries`
at `0x1000` on the left and `0x2000` on the right, and `ready` at `0x3000` and `0x4000`. See `expected.json` for the
independent evidence.
