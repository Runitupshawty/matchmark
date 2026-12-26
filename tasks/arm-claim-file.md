---
title: Read Arm claims from files
milestone: 4
order: 50
status: open
needs: arm-claim
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Matchmark/Show.lean, Matchmark/Certificate.lean, Tests/ClaimFile.lean, Tests/Show.lean, docs/claim-file.md, docs/certificate.md
check: tools/check.sh
---

## Goal

Let a [claim file](../docs/claim-file.md) say `"processor": "armv6-m"`. [The plan](../docs/design/cortex-m.md#claim-file) has an
example.

## Done when

- Code is a list of halfwords with four digits, or a binary file. Registers go by their Arm names.
- Conditions on flags and on single bits of a register work, and `"compareFlags"` does too.
- Reading a claim that was written down again gives the same claim.
- Mistakes are errors, among them RISC-V registers in an Arm claim and halfwords of the wrong length.
- `matchmark show` says such a claim in words, and a certificate holds it.
- Files for RISC-V mean the same as before.

## Notes

A valid run needs an odd `lr`. The claim has to say so with a condition; do not add it silently.
