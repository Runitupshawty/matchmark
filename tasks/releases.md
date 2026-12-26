---
title: Install Matchmark with one command
milestone: 5
order: 40
status: open
needs:
size: medium
touches: .github/workflows/release.yml, tools/install.sh, tools/test_install.py, tools/check.sh, README.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

Make releases on GitHub that somebody can install without building anything, and describe how.

## Done when

- Pushing a tag such as `v0.2.0` builds the program for Linux (x86-64 and Arm) and macOS (Arm), checks that
  it answers one example on each, and makes a release with checksums.
- `tools/install.sh` puts the program and the right Lean version in place and checks the checksum. The
  README shows the command.
- The version in `lakefile.toml`, the tag and `matchmark --version` have to agree, or the release stops.
- One release exists, and its install was tried on a machine that had neither Lean nor Matchmark.

## Notes

The program needs Lean at run time: the judge is `lake comparator`, and proofs are compiled with `lean`.
[elan](https://github.com/leanprover/elan) installs the version that `lean-toolchain` names.
