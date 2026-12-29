---
title: Add single loads and stores to the Armv6-M model
milestone: 4
order: 230
status: open
needs: arm-branches-in-the-model
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Trusted/ArmClaim.lean, Matchmark/Show.lean, Matchmark/Prove/ArmRun.lean, Tests, tools, docs
check: tools/check.sh
---

## Goal

Give the Arm model memory and cover the loads and stores of one word, halfword or byte that
[the design](../docs/design/cortex-m.md#branches-memory-and-the-stack) lists under this task, with the alignment
rule of [Memory](../docs/design/cortex-m.md#memory).

## Done when

- `State` has `mem : Mem`, and `step` and `Returns` take the parts of memory, as in the RISC-V model. `Mem`,
  `Region`, `allowed`, `readMem` and `writeMem` come from `Matchmark/Trusted/RV32.lean`; none is written again.
- `decode` and `step` cover the 16 forms of `ldr`, `ldrb`, `ldrh`, `ldrsb`, `ldrsh`, `str`, `strb` and `strh` in the
  table. A step is covered only if `allowed` holds for its address and size, and a store needs a part that may be
  written. The claim has no parts yet, so the claim passes no parts and no verdict changes.
- `Tests/ArmStep.lean` has, for each form, a load or store at an aligned address in a part, at an address that is
  not a multiple of its size (not covered), outside every part (not covered), and a store into a `read` part (not
  covered). `ldrsb` and `ldrsh` are tested with the sign bit set and clear, and an address that wraps around 2^32.
  The tests fail before the change.
- The records of objdump cover the new halfwords.
- QEMU runs every form through `tools/arm_model_check.py` with random registers, base addresses in RAM at each
  alignment, and random memory, and records the registers and the changed bytes. Unaligned accesses are run as
  well, and the harness records that they fault. The model agrees with every record.
- `tools/plant_mistakes.py` has mistakes that are all noticed: `ldrsb` zero extends, `ldrh` reads the higher byte
  first, the offset of `ldr Rt, [Rn, #4 * i]` not times four, `strb` writes two bytes, `ldr Rt, [sp, #4 * i]` reads
  from `Rt` instead of `sp`, and an unaligned word access covered.
- `matchmark show` prints each form as objdump does.
- [The design](../docs/design/cortex-m.md) moves these forms to the first table.

## Notes

Manual sections A6.7.26 to A6.7.34 and A6.7.59 to A6.7.64 have the forms, and A3.2 the alignment. The address of
`[Rn, Rm]` and `[Rn, #i]` wraps around at 2^32 like any sum. A load into `sp` is not among these forms; the register
numbers are r0 to r7, and `[sp, #4 * i]` names `sp` itself.

`Sat/Arm.lean` and `ArmCheck.lean` stay as they are: code with a load or store gets `unknown` from the search for
a proof and from the search for a difference until [arm-memory-differences](arm-memory-differences.md).

This task changes `Matchmark/Trusted/` and needs a reading by somebody else.
