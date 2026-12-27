---
title: Survey 64-bit Arm
milestone: 7
order: 20
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

Find out what there is to build on for 64-bit Arm (AArch64).
The [roadmap](../docs/roadmap.md#7-the-common-processors) says what it is for.

## Done when

- `docs/research/aarch64.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- It was tried out that a program which adds two numbers runs, or the page says what was tried and why it did not
  work.

## Notes

There are formal models: [sail-arm](https://github.com/rems-project/sail-arm), made from Arm's own
description, and [LNSym](https://github.com/leanprover/LNSym) in Lean. Say what could be used from them, and
under which terms. Look closely at register 31, which is the stack pointer in some instructions and zero in
others, and at instructions that write only the lower half of a register.

People find this task through [issue 77](https://github.com/Runitupshawty/matchmark/issues/77). Write `Closes #77`
in the pull request.
