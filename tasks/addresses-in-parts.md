---
title: Mark the words of a part of memory that hold an address
milestone: 5
order: 97
status: open
needs: moved-variables
size: medium
touches: Matchmark/Trusted/Variables.lean, Tests/Variables.lean, docs/design/moved-variables.md
check: tools/check.sh
---

## Goal

A claim with [variables that moved](../docs/design/moved-variables.md) can mark the 4-byte words that hold an address
only inside of variables. A buffer of the caller, given to the function as a part of memory, has no such marks, so a
function that stores `&x` into it gets `unknown`: the bytes of such a word do not count for `different`, and they are
not the same for `equivalent`. With marks for the words of a part, such a claim gets an answer.

## Done when

- A part of memory (`Memory`) of the compared function and of each named function can name where its 4-byte words
  that hold an address begin, counted in bytes from the start of the part.
- `equivalent` compares a marked word of a part as an address (`SameAddress`), and `different` compares it as one
  (`Near`). The bytes of a marked word are no longer compared one by one.
- `Claim.not_different_of_equivalent` still holds.
- `Tests/Variables.lean` proves that `*q = &x;`, with `q` a buffer of the caller whose first word is marked, is
  `equivalent`, and `different` when the word is not marked and the two addresses are not near.
- The design page says how the marks work, and the bullet about words outside of the variables in "Not covered" is
  gone or names what is still left.

## Notes

A mark of a part is read from the claim, so it is trusted like the marks of a variable.
