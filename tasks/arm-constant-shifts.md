---
title: Add Arm shifts by constants
milestone: 4
order: 110
status: open
needs: 
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Add Arm shifts by constants. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Cover lsls, lsrs and asrs by a constant, including movs register, through the model, search, checks and examples.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

The zero field means 32 for lsrs and asrs; lsls by zero leaves carry alone and is movs register.
