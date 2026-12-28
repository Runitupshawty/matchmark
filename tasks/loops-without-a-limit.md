---
title: Design proofs for loops without a limit and write one by hand
milestone: 3
order: 140
status: open
needs: prove-memory
size: medium
touches: docs/design/beyond-straight-line.md, tasks
check: tools/check.sh
---

## Goal

A copy loop over a buffer of any length cannot be unrolled. Its proof uses a statement that connects both loops
and stays true from round to round. In the design, the search proposes it from test runs, and Lean checks it.
[The design](../docs/design/beyond-straight-line.md#loops-without-a-known-limit) has the outline. Write such a
proof by hand for one pair, and turn it into a detailed design and tasks.

## Done when

- There is a proof, written by hand and accepted by the judge, that a loop that adds up a buffer forward
  and one that does it backward are the same for every length.
- The design says which parts of this proof a program writes, which clauses the solver gets, and how the search
  proposes the connecting statement from test runs.
- New task files cut this into pieces for one sitting each.

## Notes

The proof also has to show that both loops end, because `equivalent` says that both return.
