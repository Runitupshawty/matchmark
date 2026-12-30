---
title: Answer different when variables moved
milestone: 5
order: 76
status: open
needs: judge-moved-variables, run-moved-variables
size: small
touches: Matchmark/Cli.lean, Matchmark/Prove.lean, Matchmark/Prove/Workshop.lean, Matchmark/Prove/Library.lean, Tests/Cli.lean, Tests/VariableDifferent.lean, docs/design/moved-variables.md, examples
check: tools/check.sh
---

## Goal

`matchmark compare` takes a claim with variables that moved, looks for a difference and answers `different` with a
proof that the judge accepts.

## Done when

- `matchmark compare` answers `different` for each pair of the table in `Tests/VariableDifferent.lean` that has
  `different` there, and `unknown` with the reason for each pair that has `perhaps`.
- It never answers `different` for the other pairs.
- The answer shows the numbers of both sides for what moved.
- An example with a variable that moved is in `examples/`, with a replay on the RISC-V tools if they can do one.

## Notes

`CallDifferent.find`, `simplify`, `prove`, `Example.lines` and `perhapsText` take such claims. What is missing is the
way to them: `Workshop` writes the statement for a claim of `Calls.lean`, `Library.lean` does not have the modules
`Variables.lean` and `VariableCheck.lean`, and `compare` in `Cli.lean` answers `unknown` before a search begins.
