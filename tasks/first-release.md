---
title: Publish the first release
milestone: 5
order: 45
status: done
needs: releases
size: small
touches: .github/workflows/release.yml, tools/install.sh, README.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

Matchmark should have a release that can be installed with one command. Make it with
[the release workflow](../.github/workflows/release.yml) and [the install script](../tools/install.sh), and
repair what fails.

## Done when

- A release exists for the tag `v` followed by the version in `lakefile.toml`, with an archive for each of
  the three systems and `SHA256SUMS`.
- The command in the README was run on a machine that had neither Lean nor Matchmark, and the installed
  `matchmark compare` answered one of the examples. The pull request says which system it was.
- The README and the roadmap do not say that a release is missing.

## Notes

Pushing a tag needs write access to the repository. Tag a commit of `main` whose checks passed: the release
workflow builds it and tries one example, but does not run `tools/check.sh` again. The tag, the version in
`lakefile.toml` and `matchmark --version` have to agree.

The workflow runs only when a tag is pushed. So a real release is what tests it, and with it the download from a
release. [How to make a release](../CONTRIBUTING.md#releases) has the steps.
