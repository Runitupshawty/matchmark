---
title: Cover adr and addresses in the code on Armv6-M
milestone: 4
order: 290
status: open
needs: arm-prove-memory
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Trusted/ArmClaim.lean, Matchmark/Trusted/ClaimFile.lean, Matchmark/Prove, Tests, tools, docs
check: tools/check.sh
---

## Goal

`adr Rd, label` puts an address in the code into a register, and code then loads a table that stands behind it.
The address depends on where the code is, which a claim does not say. Cover it when the claim gives the address
of each side.

## Done when

- A claim can give the address of the first halfword of each side, as a claim from ELF files knows it. With it the
  code is a part of memory that may only be read, and its words hold the halfwords of the code.
- `adr Rd, label` is covered with an address: the address of the instruction plus 4, rounded down to a multiple of
  four, plus `4 * i`. Without an address it is not covered, and the reason names the key.
- Loads from that address read the code in memory, and the words behind the code read the same through
  `ldr Rt, [pc, #4 * i]` and through a load from the address of `adr`.
- QEMU runs `adr` at addresses at a multiple of four and two bytes behind one; objdump records cover it;
  `tools/plant_mistakes.py` has a mistake without the rounding, which is noticed.
- An example with a table of eight words behind the code, loaded through `adr`, answers `equivalent` against the
  same table in a part of memory with `holds`.

## Notes

The key is part of the claim file and needs a name that fits `left` and `right`. A store into the code is not
covered. Jumps through a register (`mov pc, Rm`, `add pc, Rm`) stay not covered.

This task changes `Matchmark/Trusted/` and needs a reading by somebody else.
