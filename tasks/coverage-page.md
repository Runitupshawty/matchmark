---
title: Show what is covered and how it was checked
milestone: 6
order: 50
status: open
needs:
size: medium
touches: tools, docs/coverage.md, README.md
check: tools/check.sh
---

## Goal

Somebody who comes with a processor, or who wants to help, should see on one page what works, how well it was
checked and where help is needed. A script writes the page from what is recorded, so that it cannot promise
more than there is.

## Done when

- `python3 tools/coverage.py write` makes `docs/coverage.md`, and `tools/check.sh` fails if the page is not up
  to date.
- For RV32I and Armv6-M it shows the instructions that the model covers, the number of cases compared with each
  tool, how many examples have which answer, and how many pairs of the benchmark got a verdict.
- For each processor on the [roadmap](../docs/roadmap.md) that is not there yet, it links to the survey if there
  is one, and otherwise to the task.
- The README links to the page.

## Notes

The numbers are in `Tests/data/`, `examples/*/expected.json` and `benchmarks/arithmetic/results.md`. The script
should count them there, not repeat them.

People find this task through [issue 75](https://github.com/Runitupshawty/matchmark/issues/75). Write `Closes #75`
in the pull request.
