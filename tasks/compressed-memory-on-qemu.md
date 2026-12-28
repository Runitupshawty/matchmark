---
title: Run the 16-bit loads and stores of RISC-V on QEMU
milestone: 5
order: 83
status: done
needs: compressed-on-qemu
size: small
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data, docs/model-check.md
check: tools/check.sh
---

## Goal

`c.lw`, `c.sw`, `c.lwsp` and `c.swsp` hold the bits of their offset in an unusual order, and the last two use
the stack pointer without naming it. [The check](../docs/model-check.md) compares what they stand for with
objdump. Run them on QEMU too, as [the calculations](compressed-on-qemu.md) are.

## Done when

- `record-half-runs` and `verify-half-runs` in `tools/model_check.py` also run each of the four at least 128
  times. The offsets include the smallest, the largest, and one for each single bit.
- Some runs of `c.lw` load into the register that held the address. Some runs of `c.swsp` store `x0`, and some
  store the stack pointer.
- The record has the 16 bytes around the address before and after, as `memory.txt` has for the 32-bit
  instructions, and the tool stops if a register changes that is not the destination.
- `lake test` compares the model with the record: which instruction comes next, all 32 registers, the 16 bytes,
  and that the bytes on both sides of them stay as they are.
- For each of the four instructions, a planted mistake in the order of the offset's bits is noticed by the new
  runs alone.
- `docs/model-check.md` says how many runs there are.

## Notes

`memory_cases`, `memory_program` and `execute_memory` in `tools/model_check.py` do this for 32-bit
instructions, and `checkMemoryRecord` in `Tests/ModelCheck.lean` compares them. Offsets here are never negative
and always a multiple of four, up to 124 for `c.lw` and `c.sw` and up to 252 for the other two.

The program for QEMU cannot use the stack pointer for anything else around `c.lwsp` and `c.swsp`.
