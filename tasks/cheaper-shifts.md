---
title: Make shifts and masks by a known number cheaper to prove
milestone: 3
order: 123
status: done
needs: sums-in-any-order
size: small
touches: Matchmark/Prove/Sat, Tests/Step.lean, Tests/Equivalent.lean
check: tools/check.sh
---

## Goal

Proofs about code with shifts by a constant should be small. A shift by a register takes five stages, one for each
of the low five bits of the amount: five rows, about 650 clauses, and five steps of the proof for each bit. With a
constant, each bit of the result is a known bit of the other number, so one row and about 64 clauses are enough.
Code that takes bytes out of a word, or puts them together, is full of such shifts and of masks.

## Done when

- `slli`, `srli` and `srai` take one row for the result, and so do the shifts by a constant of Armv6-M.
- The bits that a shift or a known mask makes zero are known, so that no clause mentions them.
- A test checks each amount from 0 to 31 for the three shifts, with several numbers.
- All six checkers need less work for the examples `bit-count-loop` and `popcount` than before, and at most
  2 percent more for the others. The numbers stand in the pull request.

## Notes

- `Operations.lean` holds the rows and the clauses of each operation. The number of rows of an instruction must not
  depend on the values. So a shift by a register keeps its five stages, also where the amount turns out to be known.
- A `Known` in `Rows.lean` says which bits of a row are the same in every run. Clauses lose the literals that are
  known to be false when they are loaded.
- Each lemma that a proof uses is checked again with every claim. `omega` makes such lemmas expensive. Small lemmas
  about `Nat` and `BitVec` from Lean's library are cheaper.
