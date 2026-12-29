---
title: Write build comparisons as JSON and Markdown
milestone: 5
order: 88
status: done
needs: builds-claims
size: small
touches: Matchmark/Builds.lean, Matchmark/Cli.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

`matchmark builds`, which compares every function of two builds of a program, should also write its result as
JSON and as Markdown, with the same content as the text.

## Done when

- `matchmark builds OLD.elf NEW.elf --json` and `--markdown` include every function category, claim path and
  answer where applicable, with the same exit code as text.
- Tests compare categories, verdicts and exit codes across formats, including duplicate, uncovered and
  one-sided functions.
- Incompatible output options are refused with a message, and existing `matchmark compare` output stays
  unchanged.

## Notes

Follow the formats of `matchmark compare`; do not let filenames or function names become markup. Keep
whole-build work in `Matchmark/Builds.lean` and changes to verdict-handling lines in `Cli.lean` small; an
independent reader checks those lines.
