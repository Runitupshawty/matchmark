---
title: Survey what a model of 64-bit Arm can build on
milestone: 7
order: 20
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

A research page should say what there is to build on for 64-bit Arm (AArch64), one of the
[common processors](../docs/roadmap.md#7-the-common-processors).

## Done when

- `docs/research/aarch64.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- The page has the commands that run a program for this processor, one that adds two numbers, on an emulator or a
  board, together with its output. Or it says what was tried and why it did not work.

## Notes

There are formal models: [sail-arm](https://github.com/rems-project/sail-arm), made from Arm's own
description, and [LNSym](https://github.com/leanprover/LNSym) in Lean. Say what could be used from them, and
under which terms. Look closely at register 31, which is the stack pointer in some instructions and zero in
others, and at instructions that write only the lower half of a register.
