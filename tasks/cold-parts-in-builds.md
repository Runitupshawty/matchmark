---
title: Answer for a function and its split-off part together
milestone: 5
order: 95
status: done
needs: calls-from-elf
size: small
touches: Matchmark/Builds.lean, docs/claim-file.md, Tests/Builds.lean
check: tools/check.sh
---

## Goal

GCC moves rarely used code of a function `parse` to a part of its own, `parse.cold`. It uses the stack frame of `parse`
and jumps back into it, so it means nothing alone. [The claim about `parse`](../docs/claim-file.md#functions-with-calls)
has the code of this part. `matchmark builds` also lists `parse.cold` like a function, and makes a claim that asks about
the part alone if it changed.

## Done when

- If `parse.cold` changed and `parse` did not, `parse` is `changed` and gets a claim.
- No claim is written about a part whose function is in the list. Its line says which function it belongs to, and does
  not count as unknown in the exit code.
- A part whose function is missing is listed as other functions are.
- The text, `--json` and `--markdown` say the same, and the documents have the new line.

## Notes

The name alone does not show a split-off part: its code is only reached from that of its function.
