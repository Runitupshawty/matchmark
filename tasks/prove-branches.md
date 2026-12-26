---
title: Prove claims about code with branches
milestone: 3
order: 60
status: done
needs: try-inputs-with-branches, paths-as-clauses, prove-limits
size: medium
touches: Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Solve.lean, Matchmark/Prove/Library.lean, Matchmark/Prove/Equivalent.lean, Tests/Equivalent.lean, docs/how-it-works.md, examples
check: tools/check.sh
---

## Goal

`Paths.lean` follows one piece of code through its branches and collects clauses. Use it in the check and in
the search, so that code with branches can be `equivalent`. [The
design](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) says what the solver is asked in the end.

## Done when

- An absolute value with a branch and the one without it from `examples/absolute` are `equivalent`. This is
  a new example.
- So are two versions of a function with an `if` and an `else` whose parts are in the other order, and a
  function with two `ret`s against one with a single `ret`.
- The theorem that connects the check with `Claim.Equivalent` uses only the three standard axioms.
- Claims without branches get the same clauses as before, or fewer.
- A test tries to get `equivalent` for two sides that differ only on one of the ways. It is refuted.

## Notes

Follow the left side first. The right side starts from the same registers, with the rows and the known
results of the left side.

`Paths.start_fits` and `Paths.follow_fits` say what is true of one side. The place behind the last instruction of the
left side keeps its truth when the right side adds rows (`Place.Holds.append`). There `Gets` says that the code
returns, and with which registers.

Joining gives a place a function for its rows that asks the two functions before it. In Lean's kernel, code with many
`if`s in a row may ask the same thing again and again. Try five in a row early on. If that is slow, turn the 32 rows
into numbers at each join, as `Sat.force` does for one number.

In the end each side has one place behind its last instruction, unless the limit on the number of steps was
too small. The last clauses say: a place that is not the end is still open, or the results differ. Both have to be
impossible. The first half is what `limited-loops` needs later, and for code that only goes forward no such
place is left.

Keep to forward branches in the tests. The limit is a number that the search passes to the check.
