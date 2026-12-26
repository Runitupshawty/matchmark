---
title: Prove claims with a limit on an input
milestone: 2
order: 30
status: done
needs: prove-comparisons
size: medium
touches: Matchmark/Prove/Sat/Check.lean, Tests, docs/roadmap.md, examples
check: tools/check.sh
---

## Goal

A claim can say that a register is below a number when the code is entered. The proofs that use a SAT
solver's steps do not know such conditions yet: `conditions` in
[`Check.lean`](../Matchmark/Prove/Sat/Check.lean) gives `none` for `.below`. Teach them.

## Done when

- `problem` gives clauses for claims with `.below` conditions, and `equivalent_of_check` still holds
  with the same statement and only Lean's three standard axioms.
- `Tests/Equivalent.lean` proves a claim that holds only because of the limit, one with two limits on
  different registers, and one with a limit and a fixed value.
- A claim that is false only for inputs that the limit leaves out is proved, and the same claim with
  the limit one higher is `refuted`.
- `docs/roadmap.md` no longer lists limits as missing. If no claim is left that holds and gets no
  proof, the tests that need one are gone.

## Notes

A limit is a comparison whose result is known to be one. So `start` can add rows for it: the number,
then `opRows .sltu (read r reg) number`, and the fact that the first row of the comparison is `1#32`.

Now `start` depends on the conditions in more than its known bits. State what the added rows hold in a
function next to `codeRows`, for example `conditionRows : List Cond → Regs → List Word`, put them into
`allRows` between the registers and the rows of the code, and prove `start_fits` with it.
