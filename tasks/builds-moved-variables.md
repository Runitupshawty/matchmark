---
title: Use variables that moved in matchmark builds
milestone: 5
order: 93
status: open
needs: variables-from-elf, prove-moved-variables, builds-claims, builds-firmware-trial
size: small
touches: Matchmark/Builds.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

`matchmark builds` writes claims with the variables that moved, so functions that only read and write global
variables at other addresses get an answer.

## Done when

- The claims of `matchmark builds --claims` name the variables that the code of each function uses.
- A function that is the same apart from addresses of variables is listed as such, and is compared.
- Tests cover two builds in which a variable moved, with one function that is `equivalent` and one that is
  `different`.
- The firmware of [the trial](builds-firmware-trial.md) is compared again, and the pull request has the new counts.

## Notes

[The trial](../docs/firmware-trial.md) found that most changed functions load or store through a register other than `sp`, and small functions
such as one that returns the address of a variable get `different` because the variable moved.
