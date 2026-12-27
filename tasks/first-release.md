---
title: Make the first release
milestone: 5
order: 45
status: open
needs: releases
size: small
touches: .github/workflows/release.yml, tools/install.sh, README.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

[The release workflow](../.github/workflows/release.yml) and [the install script](../tools/install.sh) have
never run on GitHub with a real tag. Make the first release, and repair what that shows.

## Done when

- A release exists for the tag `v` followed by the version in `lakefile.toml`, with an archive for each of
  the three systems and `SHA256SUMS`.
- The command in the README was run on a machine that had neither Lean nor Matchmark, and the installed
  `matchmark compare` answered one of the examples. The pull request says which system it was.
- The README and the roadmap no longer say that there is no release.

## Notes

Pushing a tag needs write access to the repository. Tag a commit of `main` whose checks passed: the release
workflow builds it and tries one example, but does not run `tools/check.sh` again.

Tried before this task, on a Mac: `tools/install.sh` with an archive built there and served from a local
folder, with an empty home folder, which downloaded elan and Lean. Not tried: the Linux builds, the three
jobs of the workflow, and the download from a release.
