---
title: Survey what a model of 64-bit RISC-V can build on
milestone: 7
order: 10
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

A research page should say what there is to build on for 64-bit RISC-V (RV64I and the extensions that programs use),
one of the [common processors](../docs/roadmap.md#7-the-common-processors).

## Done when

- `docs/research/rv64.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- The page has the commands that run a program for this processor, one that adds two numbers, on an emulator or a
  board, together with its output. Or it says what was tried and why it did not work.

## Notes

The [manual](https://docs.riscv.org/reference/isa/unpriv/rv64.html) is free, and the official
[formal model](https://github.com/riscv/sail-riscv) covers it. [riscv-lean](https://github.com/opencompl/riscv-lean)
has a model in Lean. Say what a model of RV64I can take over from the Matchmark model of RV32I, and look closely
at the instructions that calculate with 32 bits and extend the result.
