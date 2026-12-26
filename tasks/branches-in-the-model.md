---
title: Add branches and jumps to the processor model
milestone: 3
order: 20
status: done
needs: steps-and-returns
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Show.lean, Tests/Decode.lean, Tests/ModelCheck.lean, Tests/data/decode.txt, tools/model_check.py, docs/model-check.md, docs/claim-file.md
check: tools/check.sh
---

## Goal

Teach the model `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu` and `jal x0` (which is `j`), as [the
design](../docs/design/beyond-straight-line.md#what-a-run-is) says. The search does not have to prove anything about them yet.

## Done when

- `decode` knows the seven instructions, and `step` goes to the right place for each.
- A target that is not the start of an instruction of the same code is not covered: before the first
  one, behind the last one, or not a multiple of four bytes away. Tests try all three.
- `jal` with another register than `x0` is still not covered.
- The comparison with objdump covers the new instructions with at least 200 words for each and all
  bits of the offset, and the words that are one bit away.
- The search answers `unknown` for code with branches, with a reason that says so. The example
  `unsupported-branch` still is `unknown`.

## Notes

The bits of the offset are scattered over the word, in a different order for branches (12 bits, counted
in steps of two bytes) and for `jal` (20 bits). See the chapter "RV32I Base Integer Instruction Set" of
the [RISC-V manual](https://docs.riscv.org/reference/isa/unpriv/rv32.html), section "Control Transfer
Instructions".

A place in the code is an index, and offsets count bytes: `4 * (index : Int) + offset.toInt`.
