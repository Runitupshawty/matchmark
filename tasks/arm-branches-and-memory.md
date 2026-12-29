---
title: Design Armv6-M branches, loops and memory
milestone: 4
order: 190
status: done
needs: prove-memory
size: medium
touches: docs/design/cortex-m.md, docs/roadmap.md, tasks
check: tools/check.sh links tasks
---

## Goal

Matchmark covers Armv6-M code that calculates in a straight line. Functions from firmware also branch, loop, use memory
and save registers on the stack. For RISC-V there is [a design](../docs/design/beyond-straight-line.md) for all of this.
Write the one for Armv6-M and cut it into tasks.

## Done when

- [The Armv6-M page](../docs/design/cortex-m.md) has a table of the branches, loads, stores and stack instructions like
  the one of the instructions that calculate, and each links to the task that covers it.
- The page says what the model does, or that it does not cover the case, for: an address that is not a multiple of the
  size, a list of registers that is empty or has the address register in it, and every encoding of these instructions
  that the manual calls UNPREDICTABLE.
- The page says when `pop {pc}` is a return, and what the return address is then.
- The page says how an Armv6-M claim names memory. The keys are those of a RISC-V claim.
- The page says which definitions and which parts of the searches both processors use, and which of the new tasks need
  [one statement for all processors](one-frame.md). These tasks name it under `needs`.
- The new tasks are pieces for one sitting each, and the roadmap links them.

## Notes

A function that calls another one saves `lr` with `push`, and it can return with `pop {pc}`. A call to a function that
the claim only names is an [event](../docs/design/README.md#events), as on RISC-V.

`push` and `pop` move up to nine words at once, `ldm` and `stm` up to eight. In the RISC-V model, an instruction moves
at most one.
