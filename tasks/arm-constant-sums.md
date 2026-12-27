---
title: Add Arm sums with constants
milestone: 4
order: 100
status: open
needs: 
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Add Arm sums with constants. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Cover adds and subs with 3-bit and 8-bit constants, and rsbs with zero, from decoding through proof search and examples.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

The 3-bit form has distinct source and destination registers; the 8-bit form reads its destination. Subtraction carry means no borrow.
