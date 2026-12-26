---
title: Compare branches with QEMU
milestone: 3
order: 30
status: open
needs: branches-in-the-model
size: small
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data/execute.txt, Tests/data/versions.txt, docs/model-check.md
check: tools/check.sh
---

## Goal

The [comparison with QEMU](../docs/model-check.md) runs single instructions that calculate. Extend it to
the six branches and to `j`: is the branch taken for the same inputs?

## Done when

- There are at least 200 recorded runs for each branch, taken and not taken, with offsets forward and
  backward. The inputs include equal numbers, the smallest and largest signed numbers, and `x0`.
- `lake test` compares the model with them without needing QEMU.
- `docs/model-check.md` has the new numbers.

## Notes

A run can be a few instructions: a branch over one that writes a number to a register shows which way it
went.
