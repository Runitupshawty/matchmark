---
title: Turn Armv6-M code into RISC-V code that does the same
milestone: 4
order: 210
status: done
needs: arm-branches-in-the-model
size: medium
touches: Matchmark/Prove/ArmImage.lean, Matchmark/Prove/Sat/Arm.lean, Tests/ArmImage.lean, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

The search for proofs about RISC-V follows branches and loops and knows memory. Arm should use it instead of having a
copy. Write the *image* of Arm code, RISC-V code that does the same, and a theorem that carries a run of the image
back to a run of the Arm code, as [the design](../docs/design/cortex-m.md#what-arm-shares-with-risc-v) describes.

## Done when

- `Matchmark/Prove/ArmImage.lean` turns a list of covered Arm halfwords into a list of RISC-V words and a table from
  each Arm place to the place of its first RISC-V instruction. Every covered Arm instruction has an image; for any
  other the result is `none`.
- r0 to r14 are `x2` to `x16`, the flags are in `x17` to `x20` with the bits of `flagBit`, values in between are in
  `x21` and above, and a return puts its target into `x1` and ends with `ret`. A branch goes to the image of its
  target. A branch to a place that is not the start of an Arm instruction goes to a word that the RISC-V model does
  not decode.
- A theorem says: if the RISC-V model runs the image from a state that matches an Arm state and returns, then the
  Arm model returns from that state with the same target, and the registers and flags match. A run of the image
  whose target has bit 0 clear is not needed; the theorem asks for bit 0 of `x1` to be one before `ret`.
- `Tests/ArmImage.lean` runs every Arm example and 1000 random pieces of covered code, with branches, on random
  inputs on both models and compares the results. A planted mistake in the image, such as `bhi` as `C = 1 or
  Z = 0`, makes it fail.
- No answer of an example changes.

## Notes

`Sat/Arm.lean` already writes RISC-V calculations for each Arm instruction and proves them in `calculations_run`;
the image encodes these calculations. The RISC-V model in `Matchmark/Trusted/RV32.lean` decodes and does not
encode; the image needs an encoder from `RV32.Instr` to `Encoded` and a lemma that `decode` gives each instruction
back. A constant wider than 12 bits takes `lui` and `addi`. A `b<c>` on two flags, such as `bhi`, first works out one bit
from both, and one RISC-V branch looks at it.

The map of registers moves r0 to `x2`, one place up from `Sat/Arm.lean`, because `x1` holds the target. Use one map
for both, so that `calculations_run` serves the image.
