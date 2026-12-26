---
title: Add the multiply and divide instructions of RISC-V
milestone: 5
order: 70
status: open
needs: reuse-equal-results, steps-and-returns
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Prove, Tests, tools/model_check.py, docs/model-check.md, docs/claim-file.md
check: tools/check.sh
---

## Goal

Nearly all RISC-V firmware uses the
[M extension](https://docs.riscv.org/reference/isa/unpriv/m-st-ext.html): `mul`, `mulh`, `mulhsu`, `mulhu`,
`div`, `divu`, `rem` and `remu`. Add them to the model and to the comparison with objdump and QEMU, and prove
what is easy to prove.

## Done when

- The model covers the eight instructions, including division by zero and the smallest number divided by -1.
- The comparison has at least 200 words and 200 runs for each.
- Two sides that do the same multiplication or division are `equivalent`, also with the two factors swapped.
- A multiplication by a constant and the same with shifts and sums are `equivalent`, or a new task says what is
  missing.
- `"processor": "rv32i"` still refuses these instructions. A new name covers them.

## Notes

Multiplications of two unknown numbers are hard for a SAT solver. Do not try to settle them here.
