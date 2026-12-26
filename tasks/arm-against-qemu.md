---
title: Compare the Arm model with objdump and QEMU
milestone: 4
order: 30
status: done
needs: arm-step
size: medium
touches: tools/arm_model_check.py, Tests/ArmModelCheck.lean, Tests/Main.lean, Tests/data, docs/model-check.md
check: tools/check.sh
---

## Goal

Compare the model of Armv6-M with two tools written by others, the way the [RISC-V
model](../docs/model-check.md) is. [The plan](../docs/design/cortex-m.md#comparison-with-other-tools) has the details.

## Done when

- All 65,536 halfwords were compared with objdump, and at least 200 runs of each instruction with QEMU,
  including all 16 combinations of flags at the start.
- `lake test` compares the model with the recorded results without needing the tools.
- Every difference is explained in `docs/model-check.md`, or there is none.

## Notes

`tools/model_check.py` does this for RISC-V. Share code with it where both do the same.

A trial for the plan ran 400 cases with `qemu-system-arm -M microbit -nographic -semihosting`, and all
matched.
