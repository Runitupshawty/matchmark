---
title: Find differences in Armv6-M code with memory and a stack
milestone: 4
order: 260
status: open
needs: arm-image, arm-memory-in-claims, arm-stack-in-the-model
size: medium
touches: Matchmark/Prove/ArmImage.lean, Matchmark/Prove/ArmDifferent.lean, Tests/ArmImage.lean, Tests/ArmDifferent.lean, examples
check: tools/check.sh
---

## Goal

Extend the [image](arm-image.md) to loads, stores and the stack, and find differences in Arm code with memory by
running the RISC-V searches on it, as [the design](../docs/design/cortex-m.md#what-arm-shares-with-risc-v) says.

## Done when

- Every load, store, `push`, `pop`, `ldm`, `stm` and `sp` calculation has an image: `lw`, `lh`, `lhu`, `lb`, `lbu`,
  `sw`, `sh` and `sb` at the image of the base register, one per word for a list. `pop {..., pc}` loads its word
  into `x1` and ends with `ret`. The theorem of the image covers them, and `Tests/ArmImage.lean` compares both
  models on random code with memory.
- The parts of an Arm claim become the parts of a RISC-V claim at the images of their registers, so that
  `MemoryDifferent.lean` and `Fast.lean` search the image. Every input that they find is run on the Arm model, and
  only one that shows the difference there is an answer, proved by `armDifferent_of_shows`.
- Arm copies of the RISC-V examples [`sum-nine-of-ten`](../examples/sum-nine-of-ten/) and
  [`copy-overlapping`](../examples/copy-overlapping/) answer `different` with the same kind of input, and a pair in
  which one side forgets to restore `r4` from the stack answers `different` naming `r4`. Each answers `unknown`
  before the change.
- No answer of another example changes.

## Notes

Write the Arm examples with GNU `as` for `-mcpu=cortex-m0` and keep the source next to the claim, as the other Arm
examples do. The image keeps the alignment rule: a RISC-V access at an address that is not a multiple of its size
is not covered either.
