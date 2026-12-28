---
title: Recognize sums of the same numbers in any order
milestone: 3
order: 121
status: open
needs: prove-memory
size: medium
touches: Matchmark/Prove/Sat/Offset.lean, Matchmark/Prove/Sat/Step.lean, Matchmark/Prove/Sat/Paths.lean, Tests/Step.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

A function that adds up an array from the first element to the last does the same as one that goes from the last
to the first. For three words Matchmark proves it, for eight the SAT solver finds no answer. The search for a
proof should see by itself that both sides add up the same numbers, so that the solver has nothing to do.

## Done when

- A loop that adds up an array of ten words forward and one that does it backward are `equivalent`. An example
  shows it.
- `a + b - a` is in the row of `b`, and `(a + b) + c` in the row of `(c + a) + b`, without clauses.
- A pair in which one number is added twice and another one left out is not `equivalent`.
- The proofs for the examples and for `benchmarks/arithmetic` take no longer than before, apart from chance.

## Notes

[`Offset.lean`](../Matchmark/Prove/Sat/Offset.lean) remembers of a sum with a constant which row it starts from
and what it has more. Any sum can be remembered like this: as a list of rows, each with the number of times
that it is added (modulo 2^32), and a constant. In the order of the rows, equal sums have equal lists.

- `add` and `sub` merge two lists. A shift to the left by a constant multiplies every number in the list.
- A new sum gets a row and clauses as before, because other calculations need its bits. A sum with a list that is
  there already gets the row of the earlier one.
- A sum of sums can double the length of its list with each step. So the length needs a limit, such as 64. A
  longer sum counts as a new number: a list with only its own row.
- Lean's kernel works these lists out when it checks the proof. The advice about that is in the skill
  [extend-the-proof-search](../Matchmark/Prove/.agents/skills/extend-the-proof-search/SKILL.md).

The addresses of loads and stores need the row that a sum starts from and a constant. That is a list with one
row, added once.

Times for the pair from the Goal on a fast computer: 31 seconds for three words, 41 for four, 86 for five and 179
for six. The SMT solver Bitwuzla brings sums into [such a form][normalize], too.

[normalize]: https://github.com/bitwuzla/bitwuzla/blob/6a42ec66190b5482a0361a4ef072a84e066f1e5b/src/preprocess/pass/normalize.cpp#L689-L815
