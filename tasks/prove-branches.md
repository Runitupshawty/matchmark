---
title: Prove claims about code with branches
milestone: 3
order: 60
status: open
needs: try-inputs-with-branches, clauses-for-choices, prove-limits
size: medium
touches: Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Solve.lean, Matchmark/Prove/Library.lean, Matchmark/Prove/Equivalent.lean, Tests/Equivalent.lean, docs/how-it-works.md, examples
check: tools/check.sh
---

## Goal

Follow both sides through their branches, with an open place for each way the code can go, and turn this
into clauses. [The design](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) describes how, and which two facts have to
stay true after each step.

## Done when

- An absolute value with a branch and the one without it from `examples/absolute` are `equivalent`. This is
  a new example.
- So are two versions of a function with an `if` and an `else` whose parts are in the other order, and a
  function with two `ret`s against one with a single `ret`.
- The theorem that connects the check with `Claim.Equivalent` uses only the three standard axioms.
- Claims without branches get the same clauses as before, or fewer.
- A test tries to get `equivalent` for two sides that differ only on one of the ways. It is refuted.

## Notes

Keep to forward branches in the tests. Loops come with `limited-loops`, but nothing here should have to
change for them: the limit on the number of steps can be a number that the search passes to the check.

The two facts, for every input that counts: if the guard of a place is one, then the run gets there and
the registers hold what the rows say; and some guard is one.

This is the largest task of the milestone. If it does not fit into one sitting, first land the version
that keeps all ways separate until the end, and put the joining of places into a new task.
