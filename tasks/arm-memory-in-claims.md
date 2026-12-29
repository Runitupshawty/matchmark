---
title: Name memory in Armv6-M claims and claim files
milestone: 4
order: 240
status: open
needs: arm-memory-in-the-model
size: medium
touches: Matchmark/Trusted/ArmClaim.lean, Matchmark/Trusted/ClaimFile.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Show.lean, Tests, docs/claim-file.md, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

An Arm claim should say which memory the code may use, with the keys of RISC-V claims, as
[Claims with memory](../docs/design/cortex-m.md#claims-with-memory) describes.

## Done when

- `ArmClaim.Claim` has `memory` (parts at Arm registers with an offset, a size and `read`, `write` or `scratch`)
  and `known`, and `Cond` has `multipleOf` and `apart`, with the meaning that `Matchmark/Trusted/Claim.lean` gives
  them. `Agree` compares every byte that is not only in `scratch` parts, as for RISC-V.
- A claim file with `"format": 2` and `"processor": "armv6-m"` reads `memory`, `holds`, `multipleOf` and `apart`,
  with the same errors as for RISC-V. `at` takes `r0` to `r12`, `sp` and `lr`. `Tests/ClaimFile.lean` has a test
  for each key and each error, and they fail before the change.
- `matchmark show` describes the memory of an Arm claim with the same lines as for RISC-V.
- A test checks `Agree` with a store into a `write` part (compared) and into a `scratch` part (not compared).
- The search for a difference runs Arm code with memory on the inputs that its search for registers finds, with
  every byte zero, and answers `different` with the bytes, as the RISC-V answer does. No other answer changes.
- [The page about claim files](../docs/claim-file.md#armv6-m-claims) has the keys for Arm and an example.

## Notes

The RISC-V claim is in `Matchmark/Trusted/Claim.lean` and its file format in `Matchmark/Trusted/ClaimFile.lean`.
The Arm claim names registers by `Reg`, `Fin 15`. Use the RISC-V definitions of a part's bytes and of `apart` where
they do not name a register.

This task changes `Matchmark/Trusted/` and needs a reading by somebody else.
