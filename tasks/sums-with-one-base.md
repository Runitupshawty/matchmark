---
title: Remember sums with a constant in the search for proofs
milestone: 3
order: 112
status: open
needs: remove-tactic-search
size: medium
touches: Matchmark/Prove/Sat/Step.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Check.lean, Tests/Step.lean, Tests/Paths.lean, Tests/Equivalent.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

A compiler moves the stack pointer down and up again, and a pointer from one element to the next. The check
should remember such sums, so that it knows without the solver that `(sp - 32) + 32` is `sp`. Otherwise the
solver has to find that out from the clauses of two sums.
[The design](../docs/design/beyond-straight-line.md#which-cell-an-address-is) says how. Loads and stores need
the same to know their address.

## Done when

- Code that moves `sp` down by 32 and up again is `equivalent` to code that leaves it alone, and `sp` is in the
  row it had at the start. A test looks at the row.
- A loop that moves a pointer from `a0` to `a0 + 40` in steps of 4 is unrolled without a clause for its branch.
- The difference of two numbers with the same start is a known number.
- A sum that comes out the same on two ways through the code is in the same row, so the ways join without a choice.
- No example and no [compiler pair](../benchmarks/arithmetic/results.md) loses its verdict. The pull request says
  how the times change.
- `docs/how-it-works.md` explains it.

## Notes

An entry says `rows row = rows start + constant`, and `start` has no entry of its own. It is found by its row,
and by its start and constant. `State.calculated` and `learn` do the same for equal calculations and for
constants. A sum that is not found gets the clauses of an ordinary sum, so `opRows` and `newRows` stay as they
are.

The table is a new field of `State` and of `Paths`. Give it no default value: `Sat.step` writes down all fields of
its result in two places, and with a default value it would drop the table without a word. Arm code uses the
same `State`.
