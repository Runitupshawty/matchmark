---
title: Calculate with known numbers
milestone: 3
order: 67
status: done
needs: reuse-equal-choices
size: medium
touches: Matchmark/Prove/Sat/Step.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Check.lean, Tests/Step.lean, Tests/Paths.lean, Tests/Equivalent.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

A loop that runs 32 times counts with numbers that are the same for every input. For the search they are unknown
numbers like all others. So every round needs clauses for the counter, and after every round there are two ways,
one out of the loop and one back to its start. [Follow such code](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches)
like the same code without a loop: calculate right away with the numbers that are the same in every run, and let
a branch that compares two of them go one way.

## Done when

- Code with a loop of three rounds has one place at the end, without a guard, and its registers are in the same
  rows as after the same code without a loop.
- `lui` and `addi` that put one number together, copying a register and adding zero take no clauses.
- No claim in `examples/` gets more clauses than before.
- The theorem in `Check.lean` uses only the three standard axioms.

## Notes

`State.constants` already says which row holds which number, so that a number gets only one row. The rows of an
instruction are counted before it is known whether they are needed. Leave those out of the clauses that are not,
instead of counting them differently: then the proofs in `Step.lean` stay as they are.
