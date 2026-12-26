---
title: Plant mistakes in the processor model and see them found
milestone: 2
order: 80
status: open
needs:
size: medium
touches: tools/plant_mistakes.py, tools/test_plant_mistakes.py, tools/check.sh, docs/model-check.md, Tests/data, tools/model_check.py
check: tools/check.sh
---

## Goal

The processor model is [compared](../docs/model-check.md) with objdump and QEMU on 26,200 recorded cases.
That is only worth something if a mistake in the model would show up. Plant mistakes, one at a time,
and check that the recorded cases notice each of them.

## Done when

- `python3 tools/plant_mistakes.py` changes one place in a copy of `Matchmark/Trusted/RV32.lean`, builds the
  copy, runs the comparison, and says whether it failed as it should. It does this for each planted
  mistake and lists those that nobody noticed.
- There are at least 40 mistakes, and each operation, each field of an instruction and each constant
  in `decode` has one. Examples: `ult` for `slt`, shift amounts that are not cut to five bits, `rs1` and
  `rs2` swapped, a constant without its sign, `x0` that can be written, `ret` that keeps the lowest bit.
- All are noticed. If one was not, there are new recorded cases that notice it, made with
  `tools/model_check.py`.
- It runs with the weekly checks on GitHub, and `docs/model-check.md` says what was planted and what
  this shows.

## Notes

A mistake that does not change what the model does (for example swapping the inputs of `add`) is not a
mistake. Leave it out and say so in the tool.

The copies can be built at the same time, each in its own folder with a copy of `.lake`. A build of the
model and the comparison alone is much shorter than `lake test`.

The recorded execution comparison checks `exec`, but the return-address mask is in `run`.
The recorded `ret` inputs are linker-provided aligned addresses, so detecting a missing low-bit
mask also requires recording an odd return address and comparing the target produced by `run`.
No mutation runner or new cases have been implemented yet.
