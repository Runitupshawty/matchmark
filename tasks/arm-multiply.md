---
title: Add Arm multiplication
milestone: 4
order: 170
status: open
needs: prove-products
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Add Arm multiplication. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Cover muls through the model, search, checks and examples.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

It sets N and Z and preserves C and V. The prove-products task supplies proof search for products.
