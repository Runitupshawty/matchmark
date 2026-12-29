---
title: Design one statement for all processors, with the model as parameter
milestone: 6
order: 60
status: open
needs: arm-examples
size: medium
touches: docs/design/any-processor.md, tasks
check: tools/check.sh
---

## Goal

[Milestone 6](../docs/roadmap.md#6-a-frame-for-every-processor) gives everything that processors have in common
one place: one statement for all processors, with the processor model as its parameter. RISC-V and Armv6-M each
have a statement of their own, and the two have the same form. Write the design of the one statement.

A processor brings its registers and flags, how the bits of an instruction are read, what one instruction does,
how a function gets its arguments and returns, and which results are compared.

## Done when

- `docs/design/any-processor.md` goes through every file that is about RV32I or Armv6-M. For each it says what is
  the same for both, what is the same with other numbers, and what is different.
- It gives the statement, and what a processor brings to it, as Lean definitions that are tried out with both
  models.
- It says where an answer and a certificate name a model that nobody else has read and mark it
  `not reviewed`.
- New tasks cut the change into pieces for one sitting each. No piece changes an answer of an example or of the
  benchmark. The last one brings [the guide for adding a processor](../docs/adding-a-processor.md) up to date.

## Notes

What a verdict rests on has to stay small enough to read in one sitting, and a reader of the statement has to
see what a verdict means. [The Armv6-M design](../docs/design/cortex-m.md#a-statement-of-its-own) describes
the statement for Arm.

The Arm model takes `Mem`, `Region`, `allowed`, `readMem` and `writeMem` from `Matchmark/Trusted/RV32.lean`, and the
Arm claim names memory with the fields of the RISC-V claim ([what Arm shares with
RISC-V](../docs/design/cortex-m.md#what-arm-shares-with-risc-v)). The one statement moves these to a place of their
own. [arm-calls](arm-calls.md) waits for it, so that calls are defined once for both processors.
