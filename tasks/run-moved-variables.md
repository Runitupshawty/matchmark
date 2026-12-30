---
title: Run code whose variables moved and find differences
milestone: 5
order: 76
status: done
needs: variables-in-claim-files, run-calls, find-call-differences
size: medium
touches: Matchmark/Prove/VariableCheck.lean, Matchmark/Prove/CallRuns.lean, Matchmark/Prove/CallDifferent.lean, Tests/CallRuns.lean, Tests/VariableDifferent.lean
check: tools/check.sh
---

## Goal

Trial runs and the search for differences take the variables of a claim. Each side gets the bytes of each variable at
its own address, and the comparison uses [the meaning](../docs/design/moved-variables.md#places-and-values) of the
same values: equal numbers, and addresses of the same byte.

## Done when

- A trial run puts the same bytes into a variable on both sides, each at its own address, and the address of the
  same byte into each register and word that holds an address.
- The comparison names the first difference. A difference between two addresses that are near, such as one byte
  behind the end of a variable on each side, is told apart from one that counts.
- The search finds a difference for each pair in [the answers](../docs/design/moved-variables.md#answers) that is
  `different`, and none that counts for the others. Lean accepts the proof that it writes.
  [Another task](compare-moved-variables.md) brings it to `matchmark compare`, because the judge has to know such
  claims first.
- Trial runs give the same registers and bytes as the runs of `Side.follow` that the proofs use.

## Notes

The proofs of `different` in `Tests/Variables.lean` show what such a proof has to contain. A difference is shown for
one start, so the search can choose the bytes of the variables freely.
