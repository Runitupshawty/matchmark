---
title: Survey x86-64
milestone: 7
order: 30
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

Find out what there is to build on for x86-64.
The [roadmap](../docs/roadmap.md#7-the-common-processors) says what it is for.

## Done when

- `docs/research/x86-64.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- It was tried out that a program which adds two numbers runs, or the page says what was tried and why it did not
  work.

## Notes

There are models by others: [in ACL2](https://github.com/acl2/acl2/tree/master/books/projects/x86isa),
[in K](https://github.com/kframework/X86-64-semantics), and
[Rattle's](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md) in Lean. Say what each
was compared with. Look closely at flags that the manuals call undefined after an instruction, and say how a
model could treat them without promising too much.

People find this task through [issue 78](https://github.com/Runitupshawty/matchmark/issues/78). Write `Closes #78`
in the pull request.
