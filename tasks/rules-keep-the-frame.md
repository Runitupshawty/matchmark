---
title: Name more memory in the rules and keep the stack frame
milestone: 5
order: 89
status: open
needs: claims-stack-frame, builds-rules
size: small
touches: Matchmark/Builds.lean, docs/claim-file.md, Tests/Builds.lean, Tests/Cli.lean
check: tools/check.sh
---

## Goal

The claims of `matchmark builds` name the stack frame of each function, with the size that its code shows. Rules that
give `memory`, such as a buffer behind `a0`, replace that field and take the frame away. Then the rules have to name
the frame of each function by hand. They should be able to add parts to it.

## Done when

- Rules can say that their parts of memory come in addition to the stack frame of each function, for `all` and for
  single functions. `memory` keeps its meaning, so existing rules files give the same claims.
- The condition on `sp` stays with the frame when the rules give `assume` as well.
- A test has a function that keeps registers in a frame and stores to a buffer of its caller, with one rule for all
  functions that names only the buffer: `equivalent` for two builds that agree, `different` for a planted difference.
- An unknown or misspelled key still gives the answer `error` before a claim is written.
- [The documentation of the rules](../docs/claim-file.md#rules-for-the-claims) shows such a file.

## Notes

In [the trial with LK](../docs/firmware-trial.md), 1586 of the 1889 changed functions use memory behind registers other
than `sp`, and nearly all functions have a frame.
