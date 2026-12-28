---
title: Cover the Armv6-M comparisons cmp, cmn and tst
milestone: 4
order: 120
status: done
needs: arm-model-mistakes
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Matchmark should cover the Armv6-M instructions that compare and only set flags. The encodings are in the
[instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Matchmark covers `cmp` with a constant and in both encodings for registers, `cmn` and `tst`, in the model, in
  both searches and in an example that compares the flags.
- The records of objdump and QEMU (`tools/arm_decode_check.py`, `tools/arm_model_check.py`) cover the new
  instructions. For each of them the tests have a claim that must never get `equivalent`, and
  `tools/plant_mistakes.py` has mistakes for them that are all noticed.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

They change only the flags. The encoding of `cmp` for high registers (r8 and up) is UNPREDICTABLE if both
registers are low ones (r0 to r7): the manual does not fix what happens. So that case stays uncovered.
