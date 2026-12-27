---
title: Add Arm high-register arithmetic
milestone: 4
order: 160
status: open
needs: 
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Add Arm high-register arithmetic. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Cover mov and add with r0 through r14 and nop through the model, search, checks and examples.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

These leave flags alone. Exclude pc. A write to sp clears its lowest two bits; lr can change, so exec_lr in the SAT translation is no longer true.
