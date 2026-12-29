---
title: Prove loops behind a check for zero rounds
milestone: 3
order: 144
status: open
needs: sums-from-the-other-end
size: medium
touches: Matchmark/Prove/Loops.lean, Matchmark/Prove/Statement.lean, Matchmark/Prove/InStep.lean, Matchmark/Prove/Sat/Round.lean, Matchmark/Prove/Rounds.lean, Tests/InStep.lean, Tests/Rounds.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

Compilers turn `while (i < n)` into a check for zero rounds in front of the loop and a test at its end. `matchmark
compare` should answer `equivalent` for such a loop against another one of this form, and against one that tests at its
start. The answer is `unknown` with the reason "a test run did not get to the start of both loops".

## Done when

- `matchmark compare` answers `equivalent` for a sum of `a1` words from C, compiled by GCC with `-O1` and with `-O2`, for
  every `a1` below 2^30. The example is in `examples/`.
- The same for one of them against a loop that tests at its start.
- These do not get `equivalent`: a loop without the check, which goes round once for zero words, and a check that
  returns something else for zero words.

## Notes

At the start of such a loop, the number of rounds left is the length less one. For the length 0 the loop is never
reached. Two ways to get there:

- Take the test at the end of the loop as the place where both sides meet. It is reached once for each round, and
  never for zero rounds.
- Take the start lemma apart: either both sides get to their loops and the statement holds, or both return and agree.
  `Returns.together` then needs a form with that choice, and the solver gets the results of the runs that return early
  as in the problem for the finish.

The number of steps is then a register at the start less one, or one more than the statement counts.

`Tests/data/loops-in-step/only-zero` has a loop that lacks the check, and gets `different`.
