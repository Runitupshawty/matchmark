---
title: Read a file of hints for loops
milestone: 3
order: 147
status: open
needs: statements-from-runs
size: medium
touches: Matchmark/Prove/Hints.lean, Matchmark/Prove/Equivalent.lean, Tests/Loops.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

A user should be able to tell the search which instruction on the left goes with which one on the right, and what is
equal there, when it does not find a connecting statement itself.
[The design](../docs/design/beyond-straight-line.md#statements-from-test-runs) describes hints.

## Done when

- `matchmark compare` takes a file of hints beside the claim. It is read in its own file, because
  `Matchmark/Trusted/ClaimFile.lean` is trusted.
- A pair that the search alone answers `unknown` for gets `equivalent` with hints, and the judge accepts the proof.
- A wrong hint gives `unknown` with a reason, never a wrong verdict.
- `docs/claim-file.md` describes the file and says that no verdict rests on it.

## Notes

Hints are not part of the claim. They only change what the search tries first.
