---
title: Prove claims with multiplications and divisions
milestone: 5
order: 75
status: done
needs: multiply-and-divide, reuse-equal-results
size: medium
touches: Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Solve.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/roadmap.md, examples
check: tools/check.sh
---

## Goal

Matchmark should prove what is easy to prove about code that multiplies or divides, without describing a multiplier
to the SAT solver.

## Done when

- Two sides that do the same multiplication or division with the same two numbers are `equivalent`, also if
  the two factors are swapped. The code around it may differ.
- A multiplication by a constant and the same with shifts and sums are `equivalent`, or a new task says what
  is missing.
- A test with two different products does not get `equivalent`.
- `docs/roadmap.md` says which products are `unknown`.

## Notes

[reuse-equal-results](reuse-equal-results.md) gives the same calculation with the same rows only one row. If a
product adds such an entry and no clauses, the solver knows nothing about its number. That is safe: it can only
make a proof fail. It is enough if both sides multiply the same rows.

A multiplication by a constant is a sum of shifted numbers, so it can be written with the rows of `sll` and
`add`. The product of two unknown numbers is hard for a SAT solver, and is not part of this task.

Lean has the facts for that: `BitVec.getLsbD_mul` and `BitVec.mulRec_succ_eq` say that a product is the sum of
shifted copies of one number. The two factors may be swapped for `mul`, `mulh` and `mulhu`, and not for `mulhsu`,
which takes only the first one with its sign.

If the sums on both sides are grouped differently, their rows do not meet. Then note for each row which rows it
adds up and how often, and give equal sums one row, as [Bitwuzla][] does. This is work for a pair that fails
without it.

An unsigned division (`divu`) by a power of two is a shift: `BitVec.udiv_twoPow_eq_of_lt`. This does not hold for
`div`, which rounds toward zero. Division by zero is a case of its own: Lean's `/` gives 0, and the processor gives
all ones.

[Bitwuzla]: https://github.com/bitwuzla/bitwuzla/blob/6a42ec66190b5482a0361a4ef072a84e066f1e5b/src/preprocess/pass/normalize.cpp#L689-L815
