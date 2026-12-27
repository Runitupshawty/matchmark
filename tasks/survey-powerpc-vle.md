---
title: Survey PowerPC VLE
milestone: 9
order: 20
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

Find out what there is to build on for PowerPC with variable-length instructions (VLE), which many controllers in cars use.
The [roadmap](../docs/roadmap.md#9-more-processors) says what it is for.

## Done when

- `docs/research/powerpc-vle.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- It was tried out that a program which adds two numbers runs, or the page says what was tried and why it did not
  work.

## Notes

There is an [official manual](https://community.nxp.com/pwmxy87654/attachments/pwmxy87654/s32ds/1397/2/VLEPEM.pdf).
The hard question is what runs this code: QEMU 11.2.0 [reads every PowerPC instruction as 32
bits](https://github.com/qemu/qemu/blob/v11.2.0/target/ppc/translate.c#L5061). So look for a board that one can
buy, and for a way to get results out of it. Ghidra has
[a description](https://github.com/NationalSecurityAgency/ghidra/blob/master/Ghidra/Processors/PowerPC/data/languages/ppc_vle.sinc)
that could give a second opinion.

People find this task through [issue 80](https://github.com/Runitupshawty/matchmark/issues/80). Write `Closes #80`
in the pull request.
