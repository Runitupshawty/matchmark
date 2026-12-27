---
title: Add the compressed instructions of RISC-V
milestone: 5
order: 80
status: done
needs: branches-in-the-model, memory-in-the-model
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/ClaimFile.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Prove, Tests, tools/model_check.py, docs/model-check.md, docs/claim-file.md
check: tools/check.sh
---

## Goal

Nearly all RISC-V firmware uses the
[C extension](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html): 16-bit forms of frequent
instructions, mixed freely with 32-bit ones. Add it to the model.

## Done when

- Code can be made of 16-bit and 32-bit instructions, and branches go to every start of an instruction.
- Each compressed instruction means one that the model already has, or it is not covered.
- All 65,536 halfwords were compared with objdump.
- `"processor": "rv32i"` still refuses them. A new name covers them.

## Notes

The place of an instruction is no longer four times its number. Decide whether places count halfwords, and
what that does to existing claims and proofs, and write it down in `docs/decisions/` before changing the
model.
