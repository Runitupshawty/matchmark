---
title: Set the rules for all claims of a build comparison in one file
milestone: 5
order: 87
status: open
needs: builds-claims
size: medium
touches: Matchmark/Builds.lean, Matchmark/Cli.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

`matchmark builds` compares every function of two builds of a program. It should take one file of rules: which
registers may differ, which conditions the inputs meet, and which memory the functions use. The rules hold for
every function, and a named function can have its own.

## Done when

- `matchmark builds OLD.elf NEW.elf --claims DIR --rules FILE` reads JSON with an `all` object and a
  `functions` object keyed by function name; each holds `mayDiffer`, `assume` and `memory` fields with the
  meanings in [claim files](../docs/claim-file.md).
- A per-function field replaces the global field; an omitted per-function field uses the global field.
  Without rules, claims match `matchmark claim` defaults.
- A rule for a name in neither ELF file and malformed rules fail with a message naming the problem; no
  verdict is given for the invalid input.
- Tests inspect generated claims for global, overridden and omitted fields, and exercise unknown names and
  malformed fields; claims without rules remain unchanged.

## Notes

Use the existing claim-file parser and renderer where their interfaces apply. Per-function fields replace
rather than add to global fields so the generated claim says exactly what the user chose. Keep whole-build
logic in `Matchmark/Builds.lean` and changes to verdict-handling lines in `Cli.lean` small; an independent
reader checks those lines.
