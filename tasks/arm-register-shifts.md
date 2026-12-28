---
title: Cover the Armv6-M shifts and rotation by a register
milestone: 4
order: 130
status: open
needs: arm-model-mistakes
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Matchmark should cover the Armv6-M shifts and the rotation whose amount is in a register. The encodings are in
the
[instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Matchmark covers `lsls`, `asrs` and `rors` by a register in the model, in both searches and in an example.
- The records of objdump and QEMU (`tools/arm_decode_check.py`, `tools/arm_model_check.py`) cover the new
  instructions. For each of them the tests have a claim that must never get `equivalent`, and
  `tools/plant_mistakes.py` has mistakes for them that are all noticed.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

Only the lowest eight bits of the amount count. `asrs` by 32 or more fills the result and the C flag with the
sign. `rors` by a multiple of 32 other than 0 keeps the number and sets C to its bit 31.

The model, decoder record and QEMU execution record cover the three instructions. Their three model test groups
pass. The proof search translation has draft cases and a left-shift result lemma; the full build fails because the
translation still needs proofs for results and carry flags. The difference search and instruction text have draft
cases. The search tests, planted mistakes, example and documentation remain to be completed.
