---
title: Move to Lean 4.38
milestone: 2
order: 120
status: blocked
needs:
size: medium
touches: lean-toolchain, Matchmark/Trusted/Judge.lean, Matchmark/Cli.lean, docs/trusted-base.md, docs/research/prior-art.md
check: tools/check.sh
---

## Goal

Lean 4.38 changes what the judge has to work with: two of today's six proof checkers no longer come with
it. Move to it, and decide what replaces them.

## Done when

- Everything builds and passes with the new version, and the version numbers in the documents are right.
- `docs/trusted-base.md` says which checkers look at a proof now, and why this is enough. If that needs a
  decision, there is a new file in `docs/decisions/`.
- Old certificates either still pass `matchmark recheck`, or the answer says clearly that they were made
  with another version.

## Notes

Blocked until 4.38.0 is released. Only release candidates exist so far. The two checkers are nanoda and
lean4lean; both are projects of their own and could be fetched at a fixed version.

`Judge.read` in `Matchmark/Trusted/Judge.lean` says yes only if all six checkers of today are in the
report by name. That list has to follow the decision.
