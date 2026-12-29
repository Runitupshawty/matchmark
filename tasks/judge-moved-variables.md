---
title: Let the judge decide proofs about variables that moved
milestone: 5
order: 73
status: open
needs: variables-in-claim-files, judge-calls
size: medium
touches: Matchmark/Trusted/Challenge.lean, Matchmark/Trusted/Project.lean, Matchmark/Certificate.lean, Tests/Judge.lean, docs/trusted-base.md
check: tools/check.sh
---

## Goal

For a claim with variables the judge writes the statement of
[`Variables.lean`](../Matchmark/Trusted/Variables.lean) and decides a proof made elsewhere, as it does for
[calls](judge-calls.md).

## Done when

- The judge accepts the hand proofs `counter_moved` and `same_code_differs` of `Tests/Variables.lean` for claims read
  from files.
- It refuses each of them for a claim with another address of a variable, another size, another kind, another word
  that holds an address, or without the variables.
- The judge builds `Variables.lean` only for a claim with variables. `Project.lean` lists it.
- `matchmark recheck` checks a certificate for both proofs, and refuses it when its claim is changed.
- `docs/trusted-base.md` says that `Variables.lean` takes part in verdicts.

## Notes

A claim without variables keeps the statement of `Calls.lean`, so certificates that exist stay valid.
