---
title: Add Arm comparisons
milestone: 4
order: 120
status: open
needs: 
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Add Arm comparisons. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Cover cmp with a constant and both register encodings, cmn and tst, through the model, search, checks and examples.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

These change flags only. The high-register cmp encoding with two low registers is UNPREDICTABLE and must remain uncovered.
