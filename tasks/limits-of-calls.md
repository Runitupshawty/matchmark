---
title: Say what a named function returns and which memory it changes
milestone: 5
order: 69
status: open
needs: prove-calls
size: medium
touches: Matchmark/Trusted/Calls.lean, Matchmark/Trusted/ClaimFile.lean, docs/design/calls.md, Tests/Calls.lean
check: tools/check.sh
---

## Goal

A called function that a claim only names can answer anything, and can change all memory outside of the stacks. Often
more is known: `isdigit` returns 0 or 1, and `strlen` changes nothing. A claim can say so, and the answer lists it as a
condition.

## Done when

- A named function can have conditions for its results, of the same kinds as the conditions for the start.
- It can have a list of the memory that it changes. All other memory stays as it was.
- It can be named as one that answers the same when it is called again with the same arguments and the same memory. Two
  calls of it can then be joined, and a call whose result nobody reads can be left out.
- `Tests/Calls.lean` proves an expected answer for each of these: one pair that is `equivalent` only with the new
  condition, and one that is `different` in spite of it.
- The theorem that no claim gets both verdicts still holds.

## Notes

Compilers know the same three facts. In C they can be written down with the
[attributes](https://gcc.gnu.org/onlinedocs/gcc/Common-Attributes.html) `const` and `pure`, and a compiler that sees the
code of a function finds them itself. A pair from a compiler often needs one of them for a proof.
