---
title: Describe how to recheck a certificate with Lean alone
milestone: 2
order: 100
status: done
needs:
size: small
touches: docs/certificate.md, docs/trusted-base.md, tools/links.py
check: tools/check.sh
---

## Goal

A certificate should convince somebody who does not trust the `matchmark` program. Describe how to check
one with nothing but Lean and the files in `Matchmark/Trusted/`, step by step, so that a careful reader can
do it in ten minutes.

## Done when

- `docs/certificate.md` has a section with the commands, from an empty folder to the answer of
  `lake comparator`. The reader writes or reads the statement themselves and does not run `matchmark`.
- Somebody followed it word for word on macOS or Linux with a certificate of an example, and the pull
  request shows the output.
- It says what this still trusts, and links to `docs/trusted-base.md`.

## Notes

`Matchmark/Trusted/Judge.lean` and `Matchmark/Trusted/Project.lean` do the same in code: a fresh project with
the trusted files, the statement as `Challenge.lean`, and `proof.export` as the solution.
