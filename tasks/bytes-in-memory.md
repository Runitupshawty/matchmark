---
title: Prove claims about bytes and halves in memory
milestone: 3
order: 124
status: open
needs: prove-memory
size: medium
touches: Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Equivalent.lean, docs/how-it-works.md, examples
check: tools/check.sh
---

## Goal

Code that works on bytes and halves (16 bits) should get `equivalent` when both sides do the same, also when
the other side works on words. `lb`, `lbu`, `lh`, `lhu`, `sb` and `sh` each use a piece of a
[cell](../docs/design/beyond-straight-line.md#proofs-for-code-with-memory), four bytes of memory. Turn them
into shifts and masks.

## Done when

- Four `lbu` whose results are put together, and one `lw` from the same address, are `equivalent` if the address is a
  multiple of 4. So are four `sb` and one `sw`.
- The same with the bytes in the wrong order is not `equivalent`, and neither is `lb` in place of `lbu`.
- A copy of 16 bytes, byte by byte and word by word, is `equivalent`. An example shows it.
- Code that uses only bytes needs no condition that the address is a multiple of 4.
- Code that compares four bytes with a fixed word, byte by byte, and code that always answers 0 are `different`. The
  trial runs hardly ever have the right four bytes, so the solver has to give them.
- A byte that is stored next to another one leaves that one alone: a test for each place in a cell and each size.

## Notes

The lowest byte of a word comes first. So the byte at place `k` of a cell is `(cell >> 8 * k) & 0xff`, and with its
sign it is `cell << (24 - 8 * k)`, shifted back by 24 with `sra`. A stored byte gives
`(cell & ~(0xff << 8 * k)) | ((value & 0xff) << 8 * k)`. There are clauses for all of these, so one instruction
adds the rows of a few calculations.

The cells of a register can start at constants that are multiples of 4. The byte at `a0 + 6` is in the cell `a0 + 4`,
whether or not `a0` is a multiple of 4. Only the access itself has to be inside its part and a multiple of its own
size.
