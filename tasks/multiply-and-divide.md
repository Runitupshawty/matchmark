---
title: Add the multiply and divide instructions of RISC-V
milestone: 5
order: 70
status: open
needs: branches-in-the-model
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/ClaimFile.lean, Matchmark/Prove, Matchmark/Show.lean, Tests, Tests/data, tools/model_check.py, docs/model-check.md, docs/claim-file.md
check: tools/check.sh
---

## Goal

Nearly all RISC-V firmware uses the
[M extension](https://docs.riscv.org/reference/isa/unpriv/m-st-ext.html): `mul`, `mulh`, `mulhsu`, `mulhu`,
`div`, `divu`, `rem` and `remu`. Add them to the model, to the claim files, and to the comparison with objdump
and QEMU. Proofs about them come next, in `prove-products`.

## Done when

- The model covers the eight instructions, including division by zero and the smallest number divided by -1.
- The comparison has at least 200 words and 200 runs for each.
- A claim file with `"processor": "rv32im"` may use them. With `"rv32i"` they still get no verdict, and the
  example `unsupported-multiply` still is `unknown`.
- The search for a difference works with them: two sides with `div` and `divu` get `different`.
- The search for a proof answers `unknown` for them, with a reason that says so.

## Notes

`compressed-instructions` comes later with one more name, so names should not need a new model each.
One way: the model always covers the eight instructions, and the claim file refuses them under `rv32i`. Then
statements stay as they are. If you choose another way, say why.
