---
title: Run every Armv6-M operation with extreme numbers on QEMU
milestone: 4
order: 115
status: done
needs: arm-constant-shifts
size: small
touches: tools/arm_model_check.py, Tests/data/arm-execute.txt, Tests/ArmModelCheck.lean, docs/model-check.md
check: tools/check.sh
---

## Goal

Some mistakes in a processor model show only with the smallest and the largest numbers. The recorded runs of the RISC-V
model have [every pair of 0, 1, -1 and the smallest and largest signed numbers](../docs/model-check.md) for each
operation. The runs of the Armv6-M model have only some of these 25 pairs: 15 for `bics`, 16 for `ands` and 22 for
`adds`.

## Done when

- `Tests/data/arm-execute.txt` has a QEMU run for each operation on two registers and each of the 25 pairs. The two
  registers are different ones.
- A shift by a register also runs with the amounts 31, 32, 33, 255 and 256 for each of the five numbers. An operation
  on one register, with or without a constant, runs with each of the five numbers.
- The model agrees with all of these runs, and `lake test` fails if one of them is missing.
- `docs/model-check.md` describes them and has the new number of runs.

## Notes

`cases` in `tools/arm_model_check.py` makes two of the three registers the same in three of four runs. If these two are
the operands, the second number replaces the first, and the pair is lost.

`edge_cases` in `tools/model_check.py` makes these runs for RISC-V, and `Tests/ModelCheck.lean` looks for missing ones.
