---
title: Say what the first Arm instructions do
milestone: 4
order: 20
status: open
needs: arm-decode, steps-and-returns
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Tests/ArmStep.lean, Tests/Main.lean
check: tools/check.sh
---

## Goal

Give the model of Armv6-M the meaning of its instructions: results, flags and the final `bx lr`, as [the
plan](../docs/design/cortex-m.md#state-and-results) says. A run has the same shape as in the RISC-V model: `Next`, `step` and
`Returns`.

## Done when

- `step` covers the six instructions. `bx lr` ends the run if the lowest bit of `lr` is one, and is not covered
  otherwise.
- Tests cover all four flags for `adds` and `subs` at the edges of signed and unsigned numbers, `lsrs` by 0,
  1, 31, 32, 33, 255 and 256, instructions whose destination is also an input, and flags that have to
  stay as they were.
- That a run has at most one result is proved.

## Notes

The [list of traps](../docs/design/cortex-m.md#traps) is about exactly these instructions.
