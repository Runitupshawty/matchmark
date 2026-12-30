---
title: Keep or refuse given numbers in the rules
milestone: 5
order: 91
status: done
needs: rules-keep-the-frame
size: small
touches: Matchmark/Builds.lean, docs/claim-file.md, Tests/Builds.lean
check: tools/check.sh
---

## Goal

A part under `memory` in [the rules of `matchmark builds`](../docs/claim-file.md#rules-for-the-claims) can have
[`holds`](../docs/claim-file.md#given-numbers). The rules are accepted, and the written claim has the part without its
numbers. Under `addMemory` the same key is an error.

## Done when

- A claim from rules has the numbers that the rules give, or rules with `holds` give the answer `error` before a claim
  is written.
- A test covers `holds` under `memory` of `all` and of a function.
- The documentation of the rules says which of the two it is.

## Notes

`Fields.apply` and `Fields.applyWithCalls` in `Matchmark/Builds.lean` make the claim from the parts without `known`.
A claim about functions with calls has no `holds`.
