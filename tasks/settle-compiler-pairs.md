---
title: Settle the compiler pairs without a branch
milestone: 2
order: 50
status: open
needs: prove-comparisons, prove-shifts, prove-limits, varied-compiler-pairs, reuse-equal-results
size: medium
touches: benchmarks/arithmetic, docs/roadmap.md, tasks
check: tools/check.sh
---

## Goal

Find out why pairs in `benchmarks/arithmetic/` still come out as `unknown`. Of those in which neither side
has a branch, 95 in a hundred shall get a verdict within two minutes each on GitHub's machines. This is
what ends [milestone 2](../docs/roadmap.md#2-settle-arithmetic).

## Done when

- The table is recorded again, from a run on GitHub.
- For each pair without a verdict, the table says what took too long: the solver, or Lean's kernel, or
  something else.
- If fewer than 95 in a hundred get a verdict, there is one new task file for each cause, with the names
  of the pairs and an estimate of how many it would settle.
- Otherwise the roadmap says that milestone 2 is done and lists the rest with reasons.

## Notes

Ideas, in the order in which to try them:

- `reuse-equal-results` makes the clauses fewer.
- Sums in another order, such as `(a + b) + c` and `a + (b + c)`, are hard for a SAT solver. Keep for
  each row what it is as a sum: which rows, how often, and a constant. Rows with the same sum are equal.
- Ask the solver first whether results on the way are equal, starting with those that were equal in
  test runs. Each answer makes the next question easier.
- Leave out rows that no compared register depends on.
