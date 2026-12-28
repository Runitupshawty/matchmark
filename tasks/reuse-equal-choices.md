---
title: Use equal choices again
milestone: 3
order: 65
status: done
needs: prove-branches
size: medium
touches: Matchmark/Prove/Sat/Place.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Check.lean, Tests/Paths.lean, Tests/Equivalent.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

Two builds of a function mostly have the same branches. If two instructions calculate the same from the same rows,
[the second one gets the rows of the first](../docs/how-it-works.md#proofs-from-a-sat-solver). Where two ways
of the code meet, the registers get new rows each time, so everything behind the first `if` is calculated
twice, and the solver has to show bit by bit that both are the same. Give the second choice the rows of
the first, if both choose between the same rows by the same condition.

## Done when

- A function with five `if`s in a row, such as `if (a < b + k) a += c; else a ^= d;` for `k` from 0 to 4, is
  `equivalent` to itself without a single step of the solver. Without this it takes 41,785 steps.
- So it is to the same function with every condition turned around and the two parts in the other order.
  Without this it takes 50,578 steps, and the answer is `unknown` after a minute.
- Claims without branches get the same clauses as before.
- The theorem in `Check.lean` uses only the three standard axioms.

## Notes

`Paths.results` remembers what instructions calculated. A split and a join need something like it, with a fact for
each entry that is true of all numbers in the rows, such as "row `w` holds `x` if this bit is one, else `y`".

- A split depends on the guard before it and on the condition. The same condition with the other sign gives the
  same two guards, the other way around.
- If the two places that meet come from the same split, the run is at one of them exactly if it got to the
  split. So the guard from before the split can be the guard of the joined place, and no new one is needed.
  The choice between two rows can then depend on the condition alone, which makes it the same on both sides.
- Any other join has two guards. Look for the same join in both orders.

For one `if` the solver takes 166 steps, for three 9,992 and for five 50,578. Lean's kernel needs 2, 8 and 56
seconds to go through them on a busy computer, and the other proof checkers need more.
