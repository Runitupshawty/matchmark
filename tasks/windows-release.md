---
title: Release for Windows
milestone: 5
order: 95
status: open
needs: windows
size: medium
touches: .github/workflows/release.yml, tools/install.sh, README.md
check: tools/check.sh
---

## Goal

A release includes a Windows program and can be installed on Windows with one command.

## Done when

- The release workflow builds a Windows program and checks an example with all required proof checkers.
- One documented command installs the program and the Lean version it needs on Windows.
- The installer checks the downloaded release and says how to remove it.

## Notes

The existing installer covers Linux and macOS. Windows support needs its own installation path and a
real test of the released program.
