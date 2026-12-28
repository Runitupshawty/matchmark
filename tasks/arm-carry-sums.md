---
title: Cover the Armv6-M sums with carry, adcs and sbcs
milestone: 4
order: 140
status: open
needs: arm-model-mistakes
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Matchmark should cover the Armv6-M sum and difference that take the C (carry) flag as an input. The encodings
are in the
[instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Matchmark covers `adcs` and `sbcs` in the model, in both searches and in an example that adds two 64-bit
  numbers.
- The records of objdump and QEMU (`tools/arm_decode_check.py`, `tools/arm_model_check.py`) cover the new
  instructions. For each of them the tests have a claim that must never get `equivalent`, and
  `tools/plant_mistakes.py` has mistakes for them that are all noticed.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

These are the only Armv6-M calculations whose result depends on a flag that comes in. For `sbcs`, C means that
nothing was borrowed.
