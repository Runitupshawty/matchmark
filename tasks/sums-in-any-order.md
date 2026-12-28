---
title: Recognize sums of the same numbers in any order
milestone: 3
order: 121
status: open
needs: prove-memory
size: medium
touches: Matchmark/Prove/Sat/Total.lean, Matchmark/Prove/Sat/Step.lean, Matchmark/Prove/Sat/Paths.lean, Tests/Step.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/design/beyond-straight-line.md, examples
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

[`Total.lean`](../Matchmark/Prove/Sat/Total.lean) remembers a sum as its *total*: which rows it adds up, how many
times each of them (modulo 2^32), and a constant. This is one natural number with 64 bits for the constant and 64
bits for each row, so equal sums have equal totals.

- `add` and `sub` are one addition and one multiplication of such numbers. The upper half of each place has room for
  what goes beyond 2^32, and is cleared after that. A shift to the left by a constant multiplies the total.
- A new sum gets a row and clauses as before, because other calculations need its bits. A sum with a total that is
  there already gets the row of the earlier one.
- Lean's kernel calculates with numbers of this size in one step. With a list of rows, the number of its steps would
  grow with the rows. The advice about the kernel is in the skill
  [extend-the-proof-search](../Matchmark/Prove/.agents/skills/extend-the-proof-search/SKILL.md).
- A lemma about all 4,096 places at once needs a variable for their number. With the number itself, some proof
  checkers go through the places one by one.

The addresses of loads and stores need the row that a sum starts from and a constant. That is a total with one row,
added once.

Without totals, the pair from the Goal takes 31 seconds on a fast computer for three words, 41 for four, 86 for five
and 179 for six. The SMT solver Bitwuzla brings sums into [such a form][normalize], too.

[normalize]: https://github.com/bitwuzla/bitwuzla/blob/6a42ec66190b5482a0361a4ef072a84e066f1e5b/src/preprocess/pass/normalize.cpp#L689-L815
