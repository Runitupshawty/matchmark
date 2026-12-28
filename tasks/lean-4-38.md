---
title: Move to Lean 4.38 and require its four proof checkers
milestone: 5
order: 120
status: blocked
needs:
size: medium
touches: lean-toolchain, Matchmark/Trusted/Judge.lean, Matchmark/Cli.lean, Matchmark/Prove/Sat/Solve.lean, Tests, docs/trusted-base.md, docs/design/README.md, README.md, Matchmark/Prove/.agents/skills/find-out-why-an-answer-is-unknown/SKILL.md, benchmarks/.agents/skills/measure-compiler-pairs/SKILL.md
check: tools/check.sh
---

## Goal

The judge asks every proof checker that comes with the pinned version of Lean. Lean 4.37.1 brings six. Lean
4.38 brings four: Lean's own kernel in two modes, `con-leche` and `con-ron`. `lean4lean` and `nanoda` do not
come with it. Move to Lean 4.38, and have the judge ask the four. This waits for the release of Lean 4.38.0; a release
candidate is not enough.

## Done when

- Everything builds and passes with the new version, and the version numbers in the documents are right.
- `Judge.read` in `Matchmark/Trusted/Judge.lean` accepts a report only if all four checkers are in it by name.
- `docs/trusted-base.md`, `docs/design/README.md` and the example in `README.md` name the four checkers. Only the
  records in `docs/readings` still count six.
- A certificate made with Lean 4.37.1 either passes `matchmark recheck`, or is rejected with a reason that names
  both versions.

## Notes

`Judge.read` requires all six checkers of Lean 4.37.1 to be in the report by name.

CaDiCaL's option `factor` adds new variables to the puzzle, and the search refuses proofs with such steps
(`derivations` in `Matchmark/Prove/Sat/Solve.lean`). It is [off][factor] in version 3.0.1, which Lean 4.37.1
brings. If the new Lean brings a version where it is on, `options` in that file needs `--factor=0`.

[factor]: https://github.com/arminbiere/cadical/blob/c60730422e758ef1cebe7aeddf2dda31c996bf04/src/options.hpp#L119
