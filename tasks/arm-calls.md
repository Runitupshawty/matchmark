---
title: Cover bl and blx on Armv6-M as calls
milestone: 4
order: 300
status: open
needs: one-frame, arm-prove-memory, prove-calls, calls-through-registers
size: medium
touches: Matchmark/Trusted, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Cover `bl label` and `blx Rm` as calls, with the meaning that [calls](../docs/design/calls.md) gives them on RISC-V:
a call to a function that the claim only names is an event, and a call into code that is part of the claim runs
through it.

## Done when

- The model decodes `bl` as one 32-bit instruction from two halfwords, `11110Siiiiiiiiii` and `11J1Jiiiiiiiiiii`,
  with the offset `S:I1:I2:imm10:imm11:0` where `I1 = not (J1 xor S)` and `I2 = not (J2 xor S)`. `bl` sets `lr` to
  the address behind it with bit 0 set. `blx Rm` sets `lr` the same way and jumps to `Rm` with bit 0 cleared if bit 0
  is one; `blx pc` and an even `Rm` are not covered.
- The call statement of the one statement for all processors takes the Arm model, and a claim file for Arm reads
  the functions of [claims with calls](../docs/claim-file.md#claims-with-calls).
- The procedure call standard gives what a named function may change: r0 to r3, r12, `lr` and the flags.
- QEMU runs `bl` forward and back with offsets near both limits, and `blx` with an odd and an even register.
  Objdump records cover both. `tools/plant_mistakes.py` has a mistake with `I1 = J1`, which is noticed.
- A compiled function that calls `__aeabi_idiv` at `-O0` and at `-O2` answers `equivalent`, and a version that calls
  it with its arguments swapped answers `different`.

## Notes

`bl` is the only 32-bit instruction in this list. The other ones that start with `11110` (`msr`, `mrs`, `dsb`,
`dmb`, `isb`, `udf`) stay not covered. Calls wait for [the one statement](one-frame.md) so that the Arm calls are not
a second copy of `Matchmark/Trusted/Calls.lean`.

This task changes `Matchmark/Trusted/` and needs a reading by somebody else.
