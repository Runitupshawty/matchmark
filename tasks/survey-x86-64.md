---
title: Survey what a model of x86-64 can build on
milestone: 7
order: 30
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

A research page should say what there is to build on for x86-64, one of the
[common processors](../docs/roadmap.md#7-the-common-processors).

## Done when

- `docs/research/x86-64.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- The page has the commands that run a program for this processor, one that adds two numbers, on an emulator or a
  board, together with its output. Or it says what was tried and why it did not work.

## Notes

There are models by others: [in ACL2](https://github.com/acl2/acl2/tree/master/books/projects/x86isa),
[in K](https://github.com/kframework/X86-64-semantics), and
[Rattle's](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md) in Lean. Say what each
was compared with. Look closely at flags that the manuals call undefined after an instruction, and say how a
model could treat them without promising too much.
