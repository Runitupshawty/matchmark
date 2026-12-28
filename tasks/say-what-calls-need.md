---
title: List what an answer takes for granted about called functions
milestone: 5
order: 64
status: open
needs: calls-in-claim-files
size: medium
touches: Matchmark/Show.lean, Matchmark/Cli.lean, docs/certificate.md, Tests/Show.lean
check: tools/check.sh
---

## Goal

An answer about code with calls holds if the functions that are only named do what the claim says about them. The answer
lists this for each of them in plain English, so that a user can check it.

## Done when

- The text, `--json` and `--markdown` list for each named function what [the
  design](../docs/design/calls.md#what-the-answer-takes-for-granted) takes for granted, with the names of its registers
  and parts of memory. What does not apply is left out, such as the line about `fill` parts for a function that has
  none.
- An answer `different` says what the functions answered, such as "if the first call of `g` returns 5".
- The list is made from the claim alone, and `matchmark show` prints it too.
- Tests compare the whole text for a function with each use of memory, and for one that never returns.

## Notes

The theorem `Claim.Equivalent.meets` in `Matchmark/Prove/Calls.lean` says what follows if the named functions meet their
descriptions. Each line of the list is one part of `Function.Meets` or of `Function.Ready`.
