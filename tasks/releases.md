---
title: Prepare releases that install with one command
milestone: 5
order: 40
status: done
needs:
size: medium
touches: .github/workflows/release.yml, tools/install.sh, tools/release.py, tools/test_install.py, README.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

Prepare releases on GitHub that somebody can install without building anything, and describe how. Making
the first one is [a task of its own](first-release.md).

## Done when

- Pushing a tag such as `v0.2.0` builds the program for Linux (x86-64 and Arm) and macOS (Arm), checks that
  it answers one example on each, and makes a release with checksums.
- `tools/install.sh` puts the program and the right Lean version in place and checks the checksum. The
  README shows the command.
- The version in `lakefile.toml`, the tag and `matchmark --version` have to agree, or the release stops.

## Notes

The program needs Lean at run time: the judge is `lake comparator`, and proofs are compiled with `lean`.
[elan](https://github.com/leanprover/elan) installs the version that `lean-toolchain` names.

The program itself is one file: everything it writes for Lean is built into it. So a release holds the
program, `lean-toolchain` and the licence. `tools/release.py` has the parts of the workflow that can be
tried without GitHub.
