---
title: Let a part of memory have a size held in a register
milestone: 3
order: 145
status: open
needs: loops-without-a-limit
size: medium
touches: Matchmark/Trusted/Claim.lean, Matchmark/Trusted/ClaimFile.lean, Matchmark/Prove/Sat/Memory.lean, Tests/Loops.lean, docs/claim-file.md, docs/design/beyond-straight-line.md
check: tools/check.sh
---

## Goal

A claim should be able to say that a buffer has as many words as a register says, so that the claim forbids reading
past it. A part's size is a number now, and [the design](../docs/design/beyond-straight-line.md#what-a-claim-has-to-say)
says why that is not enough for loops over a buffer of any length.

## Done when

- A part's size can be a register times a constant, in `Claim.lean` and in claim files. Parts of a fixed size mean
  what they meant before.
- The two proofs in `Tests/Loops.lean` use such a part for the buffer of `a1` words, and the judge accepts them.
- A loop that reads one word past the buffer and does not use it is not `equivalent` to one that does not read it.
- `docs/claim-file.md` describes the field.

## Notes

This changes trusted files, so [a reader](../AGENTS.md#reading-trusted-code) who did not write it reads it.
