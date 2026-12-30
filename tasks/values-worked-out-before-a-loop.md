---
title: Match loops that use a value worked out before them
milestone: 3
order: 150
status: open
needs: stores-in-rounds
size: medium
touches: Matchmark/Prove/Statement.lean, Matchmark/Prove/InStep.lean, Matchmark/Prove/Sat/Round.lean, Tests/InStep.lean, docs/design/beyond-straight-line.md
check: tools/check.sh
---

## Goal

A compiler works out before a loop what does not change in it. A loop that stores the word in `a2` with one `sw`, and
one that stores it with two `sh`, with `srli a5, a2, 16` in front of the loop, do the same. `matchmark compare` answers
`unknown`, because no connecting statement says what `a5` holds.

## Done when

- A connecting statement can say that a register holds what the code in front of the loop put there, also if that is
  not a sum of registers times numbers.
- `matchmark compare` answers `equivalent` for the pair above, and for a loop that fills bytes with one that stores
  words made of four copies of the byte.
- The same pairs with the two halves exchanged, and with a shift by 8, are not `equivalent`.

## Notes

`Linear` in `Matchmark/Prove/Statement.lean` has registers at the start times numbers. The proof from the solver has the
rows of the code in front of the loop only in the problem for the start. The problem for a round could get the clauses
of that code too, so that a register which the loop leaves alone has the row that this code gave it.
