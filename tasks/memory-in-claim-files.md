---
title: Let claim files name memory
milestone: 3
order: 90
status: open
needs: memory-in-claims
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Matchmark/Trusted/Claim.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Show.lean, Matchmark/Certificate.lean, Tests/ClaimFile.lean, Tests/Show.lean, docs/claim-file.md, docs/certificate.md
check: tools/check.sh
---

## Goal

Read the key `memory` in claim files, and two new conditions: a register that is a multiple of a power of
two, and parts of memory that do not overlap. [The design](../docs/design/beyond-straight-line.md#memory) shows them.

## Done when

- Files with `"format": 2` may have `memory`, `multipleOf` and `apart`. Files with `"format": 1` mean the same
  as before.
- Reading a claim that was written down again gives the same claim, for random claims with memory too.
- `ClaimFile.render`, `Certificate.write` and `Show.claim` preserve all parts of a claim. Test writing a claim
  with parts and reading it back to the same claim; these functions currently leave parts out.
- Mistakes are errors: a name used twice, a name that no part has, a size of zero, an access that is not
  `read`, `write` or `scratch`, a `multipleOf` that is not a power of two.
- `matchmark show` says in words what the code may read and write, what is compared and what is not, and that
  memory means plain memory without devices.

## Notes

`apart` means that no address is in both parts. Two parts with the same register and constants can be checked
for it at once, but the condition is needed if the registers differ.
