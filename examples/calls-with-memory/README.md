# calls-with-memory

One C function that gives away the address of a variable in its stack frame, compiled without optimization and with it.
It was written for this example.

`f` puts a number into `change` and calls `limit(&change, account)`. Then it adds what `limit` has left in `change` to
the first word behind `account`, and returns it. At `-O0` the stack frame has 48 bytes and `account` is loaded from it
each time. At `-O2` it has 32, `change` is at another place in it, and `account` stays in `s0`.

The claim is of [format 3](../../docs/claim-file.md#claims-with-calls). `f` gets the two words behind `account`, and
may write to them. `limit` gets these two words, which it only reads, and the 4 bytes of `change`, which it can change.
The register with the address of `change` is not among its arguments: the address is another one on each side, and only
the memory there counts. `limit` is only named, so the answer holds for all functions that meet its description.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32`, `-O0` on the left and `-O2` on the right, and linked with `f` at
`0x1000` on the left and `0x2000` on the right, and `limit` at `0x3000` and `0x4000`. See `expected.json` for the
independent evidence.
