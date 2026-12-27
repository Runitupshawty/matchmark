---
title: Add Arm register shifts
milestone: 4
order: 130
status: open
needs: 
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Add Arm register shifts. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Cover lsls, asrs and rors by a register through the model, search, checks and examples.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

Only the lowest eight amount bits count. ASR by 32 or more fills result and carry with the sign. ROR by a nonzero multiple of 32 keeps the result and sets carry to bit 31.
