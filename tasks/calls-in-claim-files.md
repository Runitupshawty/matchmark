---
title: Read claims about code with calls from claim files
milestone: 5
order: 56
status: open
needs: meaning-of-calls
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Matchmark/Show.lean, Matchmark/Cli.lean, docs/claim-file.md, Tests/ClaimFile.lean
check: tools/check.sh
---

## Goal

A claim file can ask about a function that calls others. [The
design](../docs/design/calls.md#how-a-claim-names-a-function) has the format of such a file, and
`Matchmark/Trusted/Calls.lean` has the claim that it stands for.

## Done when

- A file with `"format": 3` gives a claim with calls: the description of the compared function, the pieces of code on
  each side with their addresses, and the functions that are only named.
- `matchmark show` prints both sides with addresses. At a call it prints the name of the function, the registers and the
  memory that it gets.
- `matchmark compare` answers `unknown` for such a claim, and the reason says that it has calls.
- The reader refuses two named functions with one name or, on one side, one address; a named function that begins inside
  of the code of the claim; pieces of code that overlap or begin at an odd address; a compared function that does not
  begin with a piece of code; and parts of memory without bytes. It refuses `"returns": false` on the compared function.
  A test shows each refusal and its message.
- Files of formats 1 and 2 give the same claims as before, and the page about claim files describes the new fields.

## Notes

The fields of a function in the file and in Lean are the same: `arguments` is `args`, `mayRead`, `results`, `memory`,
`assume`, `stack`, and `"returns": false`. A part of memory has the same form as in format 2, with one of the four uses
as its `access`.
