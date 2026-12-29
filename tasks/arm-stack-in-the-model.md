---
title: Add push, pop, ldm, stm and sp arithmetic to the Armv6-M model
milestone: 4
order: 250
status: open
needs: arm-memory-in-the-model
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Tests, tools, docs
check: tools/check.sh
---

## Goal

Cover the stack: `push`, `pop`, `ldm`, `stm`, `add sp, #4 * i`, `sub sp, #4 * i` and `add Rd, sp, #4 * i`, with
`pop {..., pc}` as a return, as [the design](../docs/design/cortex-m.md#returns) describes.

## Done when

- `decode` and `step` cover the seven forms. Each word of a list goes through `allowed`, so every word must be
  aligned and in a part. A list without registers is `none`, and so is `stm Rn!` with `Rn` in the list and not the
  lowest. `ldm Rn` with `Rn` in the list does not write back.
- `pop` with `pc` loads the other registers, raises `sp`, and ends the run with the loaded word as for `bx`: covered
  only if its bit 0 is one, with the bit cleared as the target. `lr` does not change.
- `Tests/ArmStep.lean` has `push {r4, lr}` followed by `pop {r4, pc}`, which returns to the first `lr`; a `pop {pc}`
  whose word is even (not covered); the empty lists; `ldm` with the base in the list and out of it; `stm` with the
  base lowest and not lowest; and `sp` not a multiple of four (not covered). They fail before the change.
- The records of objdump cover the new halfwords.
- QEMU runs every form with lists of one register, of all registers and random lists, through
  `tools/arm_model_check.py`; `pop {pc}` with an odd and an even word, as the harness for `bx lr` does. The model
  agrees with every record.
- `tools/plant_mistakes.py` has mistakes that are all noticed: `push` stores the highest register at the lowest
  address, `pop` does not raise `sp`, `ldm` writes back with the base in the list, `pop {pc}` keeps bit 0, and
  `sub sp` adds.
- `matchmark show` prints the lists as objdump does.
- [The design](../docs/design/cortex-m.md) moves these forms to the first table.

## Notes

Manual sections A6.7.25 (LDM), A6.7.58 (STM), A6.7.49 (POP), A6.7.50 (PUSH), A6.7.4 (ADD SP plus immediate) and
A6.7.67 (SUB SP minus immediate). `push` and `pop` move up to nine words, `ldm` and `stm` up to eight. The model's
`put` already clears the two lowest bits of a value written to `sp`; with `sp` a multiple of four, as every covered
`push` and `pop` needs, nothing is cleared.

This task changes `Matchmark/Trusted/` and needs a reading by somebody else.
