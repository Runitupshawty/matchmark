---
title: Track how large a number can be, to settle divisions by a constant
milestone: 5
order: 74
status: done
needs: remove-tactic-search
size: medium
touches: Matchmark/Prove/Sat/Step.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Library.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/roadmap.md, benchmarks/arithmetic
check: tools/check.sh
---

## Goal

Code that is right only because some number on the way is small should get `equivalent`, such as code that uses
what is left over in a division by a constant. For that the search has to work out how large a number can be,
and Lean has to check it. The four [compiler pairs](../benchmarks/arithmetic/results.md) without a branch that
get `unknown` are of this kind:

- `div3__compare-vs-div3__multiply`
- `div3__compare-vs-div3__other_scale`
- `div3__multiply-vs-div3__other_scale`
- `rem3__compare-vs-rem3__multiply`

## Done when

- These four pairs are `equivalent` within two minutes each on GitHub's machines.
- No other pair and no example loses its verdict. The pull request says how the times change.
- A test has two pieces of code that agree only for numbers up to some bound, and an input for which the
  number is one above it. The answer is not `equivalent`.
- `docs/how-it-works.md` explains the idea, and the list of pairs without a verdict in `docs/roadmap.md` is up
  to date.

## Notes

Both sides take the same estimate `q` of `x / 3`, made of shifts and sums, and the same `r = x - 3 * q`. Then
they correct the estimate in different ways: with five comparisons, with `(r * 11) >> 5`, or with
`(r * 43) >> 7`. These agree as long as `r` is below 18, and it is never above 15. A SAT solver does not find
that out: with each of 11 settings it gives no answer in 45 seconds. When it is told that the highest 28 bits
of `r` are zero, it needs a tenth of a second and 3,100 steps at most for each of the four.

So the search has to know how large `r` can be, and Lean has to check that. A shift to the right by `k` loses
less than `2^k`. Therefore each number `z` that is made from one number `x` with shifts and sums obeys
`d * z = a * x + e` with whole numbers `d > 0` and `a`, and with bounds `low ≤ e ≤ high`:

- `x` itself: `d = 1`, `a = 1`, `low = high = 0`.
- `z >> k`: `d` becomes `2^k * d`, and `low` becomes `low - d * (2^k - 1)`.
- `z << k`, a sum and a difference, if the result is neither negative nor too large for 32 bits: bring both
  numbers to the same `d` and calculate with `a`, `low` and `high`.
- Any other result starts again as an `x` of its own.

What `a`, `low`, `high` and the largest `x` say about `z` also tells whether a sum is too large or a difference
negative. For the four pairs this gives `2^32 * r = x + e` with `0 ≤ e ≤ 61039261233`, so `r` is at most 15.

A `Known` can say that some bits of a row are zero. In addition this needs a list of these facts in `State`,
the rules above in `step`, and their proof in `step_fits`. Give the solver a `Known` only if it says something
about the highest bits, because each one costs time.
