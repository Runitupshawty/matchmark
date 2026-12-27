---
title: Write answers as Markdown
milestone: 5
order: 30
status: done
needs:
size: small
touches: Matchmark/Cli.lean, Matchmark/Show.lean, Tests/Cli.lean, Tests/Show.lean, README.md
check: tools/check.sh
---

## Goal

Add `--markdown` to `matchmark compare` and `matchmark recheck`, so that an answer can stand in a pull request
or in the summary of a GitHub run.

## Done when

- The text has the verdict, the claim in words with all conditions, the disassembly of both sides next to
  each other, and for `different` the input and the results.
- Text from the claim cannot break out of the Markdown.
- Exit codes stay as they are. `--json` and `--markdown` together are an error.

## Notes

`matchmark show` has the claim in words already.
