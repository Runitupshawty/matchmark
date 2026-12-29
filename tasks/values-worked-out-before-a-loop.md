---
title: Match loops that use a value worked out before them
milestone: 3
order: 150
status: done
needs: stores-in-rounds, counters-of-steps
size: medium
touches: Matchmark/Prove/Statement.lean, Matchmark/Prove/InStep.lean, Matchmark/Prove/Sat/Values.lean, Matchmark/Prove/Rounds.lean, Tests/InStep.lean, Tests/data/loops-in-step, docs/how-it-works.md, docs/design/beyond-straight-line.md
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

A `Term` of a `Linear` value in `Matchmark/Prove/Statement.lean` is a number times an `Expr`, which can be any
calculation from the registers at the start. `InStep.calculated` follows a test run to the first step to find it. The
problem for a round has clauses for the calculation as well, because `Paths.side` gives each register its row that way.

The pairs are `halves-of-a-word`, `halves-exchanged`, `shifted-by-eight`, `byte-four-times`, `byte-twice` and `rare-half`
in [`Tests/data/loops-in-step`](../Tests/data/loops-in-step/README.md).

A value that comes from memory in front of the loop, such as a limit, is not covered.
