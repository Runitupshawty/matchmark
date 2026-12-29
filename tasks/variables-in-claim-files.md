---
title: Name variables that moved in claim files
milestone: 5
order: 72
status: open
needs: moved-variables
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Matchmark/Show.lean, docs/claim-file.md, Tests/ClaimFile.lean
check: tools/check.sh
---

## Goal

A [claim file](../docs/claim-file.md#claims-with-calls) can name the variables, constants and functions that are at
another address on each side, the registers that hold an address, and the value of `gp` on each side, as
[the design](../docs/design/moved-variables.md#the-claim) says. Reading it gives a `Variables.Claim`.

## Done when

- `docs/claim-file.md` has the new fields with an example: `variables` with `name`, `left`, `right`, `bytes`, `kind`
  and `addresses`, a list `addresses` in the description of a function, and `gp`.
- The reader refuses a variable without bytes, two variables that share a byte on one side, a variable with a byte in
  the code of the claim, a word that holds an address and does not fit into its variable, a register in `addresses`
  that is no argument or result, and a name that is used twice. Each message names the field.
- A file without the new fields gives the same claim as before, and `matchmark show` writes the new fields back in the
  same form.
- Tests read the claims of the hand proofs in `Tests/Variables.lean` from files and get the same values.

## Notes

The reader is trusted, because the judge writes the statement from what it reads. A claim with variables cannot be
decided until the judge knows them, so `matchmark compare` answers `unknown` for it, and the reason names the
variables.
