---
title: Let rules describe called functions
milestone: 5
order: 96
status: open
needs: calls-from-elf
size: medium
touches: Matchmark/Builds.lean, Matchmark/ElfClaim.lean, docs/claim-file.md, Tests/Builds.lean
check: tools/check.sh
---

## Goal

[The claim about a function with calls](../docs/claim-file.md#functions-with-calls) says of each named function which
registers and which memory it uses. `matchmark builds` finds the registers in the code, and no memory except arguments
on the stack. So if `parse` hands the address of a buffer on its stack to `read_bytes`, the claim says that
`read_bytes` cannot use the buffer, and a difference in it stays unseen or cannot be explained.

[The rules](../docs/claim-file.md#rules-for-the-claims) for `read_bytes` say what memory it uses. They count for the
claim about `read_bytes` itself, and should count in the claims about its callers too.

## Done when

- The entry of a function under `functions` changes its description in each claim that names it. `all` does not.
- A claim about a changed function and the claims about its callers have the same description of it.
- A function that is in only one file, or whose code is not in the files, can have rules.
- Tests cover a buffer on the stack of the caller, and the documentation says what the rules mean for named functions.

## Notes

`claimWithCalls` in `Matchmark/ElfClaim.lean` builds the descriptions, and `Fields.applyWithCalls` in
`Matchmark/Builds.lean` changes that of the compared function.
