---
title: Survey TriCore
milestone: 9
order: 10
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

Find out what there is to build on for TriCore, which many controllers in cars use.
The [roadmap](../docs/roadmap.md#9-more-processors) says what it is for.

## Done when

- `docs/research/tricore.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- It was tried out that a program which adds two numbers runs, or the page says what was tried and why it did not
  work.

## Notes

Infineon has the [manual of version 1.8](https://www.infineon.com/assets/row/public/documents/10/44/infineon-tricore-tc1.8-architecture-volume2-usermanual-en.pdf).
Say which version to start with, and which chips have it. QEMU 11.2.0 has the program `qemu-system-tricore`, with
a machine for Infineon's TC277 board. Ghidra has
[a description](https://github.com/NationalSecurityAgency/ghidra/tree/master/Ghidra/Processors/tricore). Look
closely at calls, which save registers in memory by themselves.

People find this task through [issue 79](https://github.com/Runitupshawty/matchmark/issues/79). Write `Closes #79`
in the pull request.
