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

The [C extension](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html) of RISC-V has 16-bit forms of
frequent instructions, which may be mixed freely with 32-bit ones. Add it to the model.

## Done when

- Code can be made of 16-bit and 32-bit instructions, and branches go to every start of an instruction.
- Each compressed instruction means one that the model already has, or it is not covered.
- All 65,536 halfwords were compared with objdump.
- `"processor": "rv32i"` still refuses them. A new name covers them.

## Notes

With 16-bit instructions the address of an instruction is not four times its number.
[Places in the code](../docs/design/README.md#places-in-the-code) says what a place counts.
