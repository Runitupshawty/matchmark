---
title: Prove Armv6-M code with branches and loops equivalent
milestone: 4
order: 220
status: done
needs: arm-image
size: medium
touches: Matchmark/Prove/ArmEquivalent.lean, Matchmark/Prove/Sat/ArmCheck.lean, Tests/ArmEquivalent.lean, examples, docs
check: tools/check.sh
---

## Goal

Run the RISC-V search for proofs on the [image](arm-image.md) of Arm code, so that Arm code with branches and loops
gets `equivalent` where RISC-V code of the same shape does.

## Done when

- `ArmEquivalent.lean` builds the proof from the image with `Sat/Paths.lean` and the pieces of `Sat/Check.lean`
  (`side_fits`, `compare_same`), and carries it to the Arm claim with the theorem of the image. The conditions on a
  bit or a flag and the lowest bit of each target enter as known bits, as in `Sat/ArmCheck.lean`.
- New examples get `equivalent`, each checked by the kernel and by Z3: a maximum with `bge` against one with `blt`,
  an absolute value with a branch against one without, and a loop with a known limit against its unrolled form.
  Each fails before the change with `unknown`.
- Every Arm example keeps its answer. The time and the number of clauses for each one before and after are in the
  pull request; none takes more than twice as long.
- The straight-line search of `Sat/ArmCheck.lean` is removed if the image serves every Arm example as well, and
  otherwise the pull request says which example needs it.
- [The roadmap](../docs/roadmap.md#4-arm-cortex-m) and [the design](../docs/design/cortex-m.md) say that Arm code
  with branches and loops can be proved equivalent.

## Notes

A proof that imports `ArmImage.lean` needs it in the list of `Matchmark/Prove/Library.lean`, after `Sat/Arm.lean`. The
kernel works out the image, so measure how long that takes for the longest Arm example: `lineOf` adds up all parts
before a goal for every branch.

Loops by rounds and loops in step (`Prove/Loops.lean`, `Prove/InStep.lean`) take RISC-V code. Try one Arm loop
with each. [Loops in step](arm-loops-in-step.md) says what the second needs.
