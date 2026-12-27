---
title: Do not search twice for the same answer
milestone: 5
order: 20
status: done
needs:
size: medium
touches: Matchmark/Cli.lean, Matchmark/Certificate.lean, Matchmark/Prove/Library.lean, Tests/Cli.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

Whoever checks a project on each change asks the same questions again and again. Keep the certificate of each
verdict in the user's cache folder, and use it when the same claim comes again. The judge still looks at the
proof every time.

## Done when

- A second `matchmark compare` with the same claim takes about as long as a recheck, and the answer says that
  a kept proof was used.
- The kept proof goes through the judge with the claim of *this* call. A test replaces the kept files by a
  certificate for another claim, by a proof of `different`, and by nonsense. None of them leads to a wrong
  verdict: the search starts over.
- `--fresh` searches in any case. `unknown` is not kept.
- The folder does not grow without limit, and two runs at the same time do not disturb each other.

## Notes

`Library.cache` finds the cache folder and `Library.compiled` shows how a lock is used. Name the entries by a
hash of the claim and of the Matchmark version.
