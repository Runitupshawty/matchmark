---
title: Have proofs about code with calls judged
milestone: 5
order: 57
status: open
needs: calls-in-claim-files
size: medium
touches: Matchmark/Trusted/Challenge.lean, Matchmark/Trusted/Project.lean, Matchmark/Certificate.lean, Tests/Judge.lean, docs/trusted-base.md
check: tools/check.sh
---

## Goal

The judge decides proofs about claims with calls. It writes the statement for such a claim in Lean, compares it with the
statement of the proof, and gives the proof to all checkers, as it does for claims without calls.

## Done when

- The judge accepts a proof that the two versions of `return g(2 * x) + 1;` in `Tests/Calls.lean` are `equivalent`, and
  a proof that `g(); h();` and `h(); g();` are `different`.
- It refuses each of these proofs for a claim with another instruction, another address, another description of `g`, or
  without a named function.
- `matchmark recheck` checks a certificate for both of them, and refuses it when its claim is changed.
- The page about trusted code says what the verdicts for such claims rest on.

## Notes

`Matchmark/Trusted/Calls.lean` and the files that proofs about calls import belong into `Library.files`. Claims without
calls keep their statement, so their certificates stay the same.
