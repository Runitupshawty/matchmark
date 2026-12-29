---
title: Prove claims about bytes and halves in memory
milestone: 3
order: 124
status: done
needs: prove-memory
size: medium
touches: Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Equivalent.lean, docs/how-it-works.md, examples
check: tools/check.sh
---

## Goal

Code that works on bytes and halfwords should get `equivalent` when both sides do the same, also when the other
side works on words. A [cell](../docs/design/beyond-straight-line.md#proofs-for-code-with-memory) of memory has four
bytes where a proof meets only whole words, and [one byte](../docs/design/beyond-straight-line.md#bytes-and-halfwords)
where `lb`, `lbu`, `lh`, `lhu`, `sb` or `sh` use it.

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

A load of several bytes needs one row for the number that they are together, and a store needs a row for each byte of
the number. Both are found again when the same bytes or the same number come up once more. So a proof does not
compare them bit by bit.

Code that uses only whole words keeps its cells of four bytes and its proofs.
