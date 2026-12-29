---
title: Cover addresses that auipc makes in code whose variables moved
milestone: 5
order: 78
status: open
needs: moved-variables
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/Calls.lean, docs/design/moved-variables.md, Tests/Variables.lean
check: tools/check.sh
---

## Goal

Position-independent code and the medium code model get the address of a variable with `auipc`, which adds a number
to the address of the instruction. The code is at another address on each side, so the result is another number on
each side. Give `auipc` a meaning in the model and in [the design](../docs/design/moved-variables.md).

## Done when

- The RV32 model decodes `auipc` and the run gives it the address of the instruction.
- `docs/design/moved-variables.md` has a row for `auipc a5, 0; lw a0, 16(a5)` that reads a variable that moved, and
  its answer.
- `Tests/Variables.lean` proves that answer, and `different` for a function that returns what `auipc` gives as a
  number.
- [`calls-through-registers`](calls-through-registers.md) links to this task for `auipc`.

## Notes

The address of the code of each side is part of the claim, so `auipc` gives the same as `lui` with a number that
depends on the side. Two addresses that `auipc` gives belong to the same variable if they have the same offset from
it.
