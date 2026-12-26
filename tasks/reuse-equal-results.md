---
title: Give equal calculations one row
milestone: 2
order: 60
status: open
needs: prove-shifts, prove-limits
size: medium
touches: Matchmark/Prove/Sat/Check.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

Two versions of a function often calculate the same thing at some point. Today each instruction gets
rows of its own, and the SAT solver has to find out that they are equal, bit by bit. If an operation
with the same input rows was done before, use its row again.

## Done when

- `steps` remembers what was calculated: the operation, its two input rows and the row of the result.
  If the same comes again, the register points to the earlier row, and no clauses are added.
- Operations that give the same result with swapped inputs (`add`, `xor`, `and`, `or`) are recognised
  with swapped inputs too. Equal constants get one row.
- `equivalent_of_check` still holds with the same statement and only the three standard axioms.
- A claim whose two sides are the same code, 200 instructions long with sums and shifts, is proved in
  a test, and the pull request says how long it took before and after.
- `docs/roadmap.md` says what is still too long.

## Notes

Numbering the rows can stay as it is: the rows of the repeated instruction simply are not mentioned in
any clause. So `codeRows` and `allRows` do not change. `State` gets a list of what is known, and
`State.Fits` says that each entry is true: `rows z = op.eval (rows x) (rows y)`.

Today even two identical pieces of code with 400 instructions of all kinds come out as `unknown`: the
solver does not finish in a minute.

The kernel goes through this list, so a plain list that is searched from its newest entry is fine for a
few hundred instructions. Measure before making it faster.

A first attempt built the current branch but did not implement the cache. The cache's validity must
survive input conditions and the reset to the original register rows between the two runs in
`problem`; `State.Fits` must carry those facts through both runs. A 200-instruction identical-code
baseline alternating `addi` and `sll` was stopped after 25 seconds without a result, so this is not
a completed timing.
