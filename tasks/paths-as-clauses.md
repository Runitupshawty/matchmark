---
title: Follow code along all its ways and collect clauses
milestone: 3
order: 55
status: done
needs: branches-in-the-model, clauses-for-places, reuse-equal-results
size: medium
touches: Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Library.lean, Tests/Paths.lean, Tests/Main.lean
check: tools/check.sh
---

## Goal

Write the function that follows one piece of code through its branches and collects the clauses, and the
theorem behind it. It always goes on at the open place with the smallest index, as [the
design](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) says. The check and the search start to
use it in the next task, `prove-branches`.

## Done when

- The function goes through code with branches, jumps and more than one `ret`, with a limit on the number of
  steps. An instruction that calculates does what `step` in `Check.lean` does, and also uses earlier results
  again. A branch splits its place. A place that gets to the index of another one is joined with it. A `ret`
  leads to a place behind the last instruction.
- The theorem says for every input: with the right numbers in the new rows, all clauses are true, each
  place tells the truth about the run, and the run is at one of the places. It uses only the three standard
  axioms.
- A test takes three functions and 1,000 made-up inputs for each: an absolute value with a branch, an `if`
  with an `else`, and a function with two `ret`s. The right numbers make all clauses true. In the end there
  is one place, its guard is one, and its rows hold the registers that the model ends with.
- Another test turns the sign of one guard around, and some clause is false.
- Code without a branch gives the same clauses as `steps` in `Check.lean`.

## Notes

`Place.lean` has the pieces for a branch and for joining. New is the walk through the code.

What is true for all rows that start with the numbers `vs` stays true when `vs` gets longer. So a step only has
to look at what it adds. `Paths.follow_fits` says that there are numbers for the new rows, and not which ones. That
is enough for the check, and the function that calculates them is only in the test. The same for a place:
`Place.Holds` speaks about all rows that start with `vs`, so nobody has to show that a place only uses rows that are
there.

`Here` is "the run that starts at instruction 0 with these registers gets to this instruction with those".

- The start is one place at index 0. Its guard is a literal that is always true, such as bit 0 of `x0` being
  zero.
- The earlier results speak about rows, so they are true at every place, no matter which way the run took.
- A run that goes past the last instruction has not returned. The function has to give up there, and not
  take it for a `ret`.
- `beq` and `bne` ask whether two rows are equal, `blt` and `bge` need `slt`, and `bltu` and `bgeu` need
  `sltu`.
