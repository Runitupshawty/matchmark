---
title: Add a condition for small signed numbers to Arm claims
milestone: 4
order: 180
status: open
needs: signed-arguments, arm-claim-file
size: medium
touches: Matchmark/Trusted, Matchmark/Show.lean, Matchmark/Prove, Tests, tools/plant_mistakes.py, examples, docs/claim-file.md
check: tools/check.sh
---

## Goal

A C function with an argument of the type `signed char` or `short` gets a whole register on Arm too, and
[the procedure call standard](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst) says that the
register holds the number with its sign. An Arm claim cannot say this, so two versions of such a function can be
`different` with a value that no caller passes. A RISC-V claim has the condition
[`signed`](../docs/claim-file.md#the-keys) for this.

## Done when

- An Arm claim has the condition `{"register": "r0", "signed": 8}`: the register, read as a signed number, is from -128
  to 127. With `16` it is from -32768 to 32767. Any other number is an error that names the two.
- Two versions of `x > 9` for a `signed char`, one of which extends the sign once more, are `equivalent` with the
  condition and `different` without it. An example has the first.
- Both searches use the condition, also together with other conditions on the same register.
- `matchmark show` and the statement that the judge gets have the condition.
- `docs/claim-file.md` describes the condition under Armv6-M claims.

## Notes

Arm claims have their own conditions: `Cond` in `Matchmark/Trusted/ArmClaim.lean`, the reader `armCondition` in
`ClaimFile.lean`, `armCond` in `Challenge.lean`, and in `Matchmark/Prove` the files `ArmDifferent.lean` and
`Sat/ArmCheck.lean`. The trusted ones need an independent reading. `signFamilies` in `Sat/Check.lean` says the range in
clauses for RISC-V.

`tools/check.sh` does not try the mistakes of `tools/plant_mistakes.py`, so run the script, and plant mistakes for the
new condition in it.
