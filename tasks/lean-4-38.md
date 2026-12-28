---
title: Move to Lean 4.38 and require its four proof checkers
milestone: 5
order: 120
status: blocked
needs:
size: medium
touches: lean-toolchain, Matchmark/Trusted/Judge.lean, Matchmark/Cli.lean, docs/trusted-base.md, docs/design/README.md, README.md
check: tools/check.sh
---

## Goal

The judge asks every proof checker that comes with the pinned version of Lean. Lean 4.37.1 brings six. Lean
4.38 brings four: Lean's own kernel in two modes, `con-leche` and `con-ron`. `lean4lean` and `nanoda` do not
come with it. Move to Lean 4.38, and have the judge ask the four.

## Done when

- Everything builds and passes with the new version, and the version numbers in the documents are right.
- `Judge.read` in `Matchmark/Trusted/Judge.lean` accepts a report only if all four checkers are in it by name.
- `docs/trusted-base.md`, `docs/design/README.md` and the example in `README.md` name the four checkers, and no
  document counts six.
- Old certificates either still pass `matchmark recheck`, or the answer says clearly that they were made
  with another version.

## Notes

Blocked: this needs the release of Lean 4.38.0. A release candidate is not enough.

`Judge.read` requires all six checkers of Lean 4.37.1 to be in the report by name.
