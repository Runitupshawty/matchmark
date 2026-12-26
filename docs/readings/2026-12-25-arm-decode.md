# Which halfwords are Armv6-M instructions

Read on 2026-12-25 by an AI agent (claude-opus-5-6) that had not written it:

- `b3e53f9b1aca` `Matchmark/Trusted/Armv6M.lean`

They compared the opcode, the fields and the order of the operands of each of the six forms with the
encodings of Armv6-M. The test compares the decoder with a record from `objdump`. To check that record
by other means, they had the GNU assembler translate all 3,201 combinations of operands: each one is in
the record with exactly these operands. Beyond them, the record only has six `bx lr` with low bits that
should be zero, and the decoder refuses these.

No verdict uses this file yet.
