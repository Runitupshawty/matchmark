---
title: Add clauses that choose between two numbers
milestone: 3
order: 50
status: done
needs:
size: small
touches: Matchmark/Prove/Sat/Choice.lean, Matchmark/Prove/Library.lean, Tests
check: tools/check.sh
---

## Goal

Proofs about code with branches need three more kinds of clauses ([the
design](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches)): a number that is one of two others,
depending on a bit, and "and" and "or" of single bits. Write them and prove them. Using them is not part of this task.

## Done when

- There are clause families for `w = if g then x else y`, where `x`, `y` and `w` are rows and `g` is a single
  bit of a row, given as a `Lit`.
- There are families for a bit that is `g and h` and for one that is `g or h`, where `g` and `h` are
  literals, so either of them may be negated.
- Each has a theorem like `xorFamilies_hold` in `Matchmark/Prove/Sat/Bitwise.lean`, with only the three
  standard axioms.

## Notes

`Family` has `fixed` literals, which stay the same for all 32 clauses, and `moving` ones. The bit `g` is
`fixed`. For single bits use families with `count := 1`.
