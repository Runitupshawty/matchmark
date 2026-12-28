---
title: Compare branches in mixed 16-bit and 32-bit RISC-V code with QEMU
milestone: 5
order: 84
status: open
needs: compressed-on-qemu
size: small
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data, docs/model-check.md
check: tools/check.sh
---

## Goal

A branch says how many bytes to go. In code that mixes 16-bit and 32-bit instructions, the model adds up sizes
to find the instruction that starts there (`startingAt` and `target` in `Matchmark/Trusted/RV32.lean`). Direct
tests and [proofs](../Tests/Compressed.lean) look at this sum. This task compares it with another tool.

## Done when

- `record-half-runs` and `verify-half-runs` in `tools/model_check.py` also run `c.beqz`, `c.bnez`, `c.j`, the
  six 32-bit branches and `jal x0`, each at least 64 times, in pieces of code that mix both sizes. They go
  forward and backward, and the conditional ones both ways.
- Each record has the whole piece of code, which of its instructions is the branch, the numbers that it
  compares, and how many bytes from the start of the code the run went on.
- `lake test` compares the model with the record. The test finds the instruction that starts at the recorded
  byte from the recorded code, without the model's own functions for sizes and targets.
- The tool stops with an error if a register changes.
- Two planted mistakes are noticed by the new runs alone: one in the size of a 16-bit instruction, and one in
  the place where a branch leads.
- `docs/model-check.md` says how many runs there are, and its list of what is not checked leaves this out.

## Notes

A way to see where a branch leads: fill the code around it with `ebreak` (four bytes) and `c.ebreak` (two
bytes) in a random order. The run stops at the first instruction that it reaches, and `mepc` is its address.
[The calculations](compressed-on-qemu.md) are run in this way too. The model does not cover the two, but the
test makes only one step, from the branch.

A branch into the middle of a 32-bit instruction is not covered. Do not record any: the model has to refuse
them, and direct tests check that.
