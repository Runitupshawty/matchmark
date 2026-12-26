---
title: Try out proofs for loops of any length
milestone: 3
order: 140
status: open
needs: prove-memory
size: medium
touches: docs/design/beyond-straight-line.md, tasks
check: tools/check.sh
---

## Goal

A copy loop over a buffer of any length cannot be unrolled. [The design](../docs/design/beyond-straight-line.md#loops-without-a-known-limit)
has only the idea: a statement that connects both loops and stays true from round to round. Try it out by
hand for one pair, and turn what you learn into a design and tasks.

## Done when

- There is a proof, written by hand and accepted by the judge, that a loop that adds up a buffer forward
  and one that does it backward are the same for every length.
- The design says which parts of this proof a program can write, which clauses the solver gets, and how
  the connecting statement could be found.
- New task files cut this into pieces for one sitting each.

## Notes

The proof also has to show that both loops end, because `equivalent` says that both return.
