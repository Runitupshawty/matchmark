---
title: Survey 64-bit RISC-V
milestone: 7
order: 10
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

Find out what there is to build on for 64-bit RISC-V (RV64I and the extensions that programs use).
The [roadmap](../docs/roadmap.md#7-the-common-processors) says what it is for.

## Done when

- `docs/research/rv64.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- It was tried out that a program which adds two numbers runs, or the page says what was tried and why it did not
  work.

## Notes

The [manual](https://docs.riscv.org/reference/isa/unpriv/rv64.html) is free, and the official
[formal model](https://github.com/riscv/sail-riscv) covers it. [riscv-lean](https://github.com/opencompl/riscv-lean)
has a model in Lean. Say what a model of RV64I could take over from ours for RV32I, and look closely at the
instructions that calculate with 32 bits and extend the result.

People find this task through [issue 76](https://github.com/Runitupshawty/matchmark/issues/76). Write `Closes #76`
in the pull request.
