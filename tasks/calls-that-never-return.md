---
title: Find the functions that never return in compiled files
milestone: 5
order: 94
status: open
needs: calls-from-elf
size: small
touches: Matchmark/ElfClaim.lean, Matchmark/Builds.lean, docs/claim-file.md, Tests/Elf.lean, Tests/Builds.lean
check: tools/check.sh
---

## Goal

A function such as `panic` never comes back. A compiler puts nothing behind a call of it, so the code of its caller seems
to run on into the next function. A [description](../docs/claim-file.md#claims-with-calls) can say
`"returns": false`, and `matchmark claim` never writes that: a user has to add it by hand.

## Done when

- `matchmark claim` writes `"returns": false` for a named function if its code shows, in both files, that no path from
  its first instruction returns. A function whose code is missing, or whose code has an instruction that is not followed,
  returns.
- Registers and stack are followed only up to such a call.
- `matchmark builds` does not say that the code "runs on past its last instruction" if that instruction calls such a
  function, and the same code with such a call is `same code`.
- Tests cover a function that ends in a loop, one that calls another one that never returns, two that call each other,
  and one that returns on one path only.

## Notes

In [the firmware trial](../docs/firmware-trial.md), 6 functions with the same words get the reason "the code runs on
past its last instruction".
