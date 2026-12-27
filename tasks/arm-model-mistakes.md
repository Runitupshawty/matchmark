---
title: Plant mistakes in the Arm model
milestone: 4
order: 95
status: done
needs:
size: small
touches: tools/plant_mistakes.py, tools/test_plant_mistakes.py, docs/model-check.md
check: tools/check.sh
---

## Goal

`tools/plant_mistakes.py` puts one mistake at a time into a copy of a trusted file and shows which test notices it. It
does so for the RISC-V model and for claims, but not for the Arm model in `Matchmark/Trusted/Armv6M.lean`. Add that
list, so that every group of Arm instructions that comes later can bring its own entries.

## Done when

- The tool has a list for `Armv6M.lean`. Each covered instruction has a mistake in its bits and one in what it
  computes. Each rule about flags has one too: N and Z from the result, C and V of a sum and of a difference, C of a
  shift by 0, by 32 and by more, and the flags that an instruction leaves alone.
- The recorded results of objdump or QEMU notice every one of them, and the output says which of the two it was. If
  nothing notices a mistake, a test for it comes first.
- `--only` takes the new names, and the weekly check runs the list with the others.

## Notes

`run_file` in the tool is the nearest pattern: it builds a group of tests in the copy and runs it. Here the groups are
`Tests/ArmDecode.lean` and `Tests/ArmModelCheck.lean`. Swapping the inputs of `ands`, `orrs`, `eors` or `adds` changes
nothing, so it is no mistake.
