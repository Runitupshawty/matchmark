# calls-in-a-loop

One C function with a call in a loop, compiled without optimization and with it. It was written for this example.

`tries` asks `ready(line)` until it answers something else than 0, at most ten times, and returns how many times the
answer was 0. How often it calls `ready` depends on the answers, so there are eleven ways through the code. At `-O0`
the loop has its condition at the end, and `n` and `line` are in the stack frame. At `-O2` the condition comes after
the call, and `n`, `line` and the 10 are in `s0`, `s1` and `s2`.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls): `tries` gets `a0` and returns `a0`. `ready` is
only named, so the answer holds for all functions that meet its description.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O0` on the left and `-O2` on the right, and linked with `tries`
at `0x1000` on the left and `0x2000` on the right, and `ready` at `0x3000` and `0x4000`. See `expected.json` for the
independent evidence.
