---
title: Plant mistakes in the Arm model
milestone: 4
order: 95
status: open
needs: 
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Plant mistakes in the Arm model. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Add mutations of Armv6M.lean to tools/plant_mistakes.py and show that the recorded objdump and QEMU results notice them.
- Independent objdump and QEMU records cover the new encodings and behavior; tests try to obtain a wrong verdict.
- The instruction table and model-check counts describe what is covered.

## Notes

The existing mutations cover the RISC-V model and the Arm claim, but not the Arm instruction model.
