---
title: Prove that a claim without variables is a claim about calls
milestone: 5
order: 94
status: open
needs: moved-variables
size: small
touches: Matchmark/Prove/Variables.lean, Tests/Variables.lean
check: tools/check.sh
---

## Goal

[The design](../docs/design/moved-variables.md) says that a claim without variables, without registers that hold an
address and without values for `gp` asks for the same as a claim of `Calls.lean`. Prove it.

## Done when

- `Matchmark/Prove/Variables.lean` proves that such a claim is `equivalent` exactly when the claim of `Calls.lean`
  with the same functions is, and the same for `different`.
- `Tests/Variables.lean` uses it to carry over a proof from `Tests/Calls.lean`.
- `docs/design/moved-variables.md` no longer lists it under "Not covered".

## Notes

`Claim.leftSide` puts the bytes of the variables in front of the memory of the function, so without variables the two
sides are those of `Calls.lean`. `SameAddress` without variables is equality outside of the stacks, which is what
`Calls.Partners` has.
