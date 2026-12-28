---
title: Prove claims about separate buffers
milestone: 3
order: 122
status: open
needs: prove-memory
size: small
touches: Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/claim-file.md, examples
check: tools/check.sh
---

## Goal

A function that copies from one buffer to another has two pointers. Only the claim can say that they do not
point to the same bytes, with `{"apart": ["from", "to"]}`. The search for a proof should use this condition, so
that a store through one pointer is known to leave the other buffer alone.
[The design](../docs/design/beyond-straight-line.md#two-cells-that-may-be-the-same) says how.

## Done when

- A function that copies four words one after another, and one that loads all four before it stores the first, are
  `equivalent` if the claim says that the buffers are apart. An example shows it.
- Without this condition the same pair is not `equivalent`.
- With three buffers of which the claim keeps only two apart, a store that may reach the third one does not get
  `equivalent`.
- Code that only loads through its two pointers needs no such condition.
- With a buffer to write to and a stack in one claim, saved registers do not count if the two are apart. Without
  this condition the reason says what is missing.

## Notes

An `apart` condition is about two whole parts. It says something about two cells (four bytes of memory each) if
one lies in the first part and the other in the second. For three buffers a claim needs three conditions.
