---
title: Compare two builds of a real firmware
milestone: 5
order: 86
status: open
needs: builds-claims
size: medium
touches: docs, tasks
check: python3 tools/tasks.py check
---

## Goal

Compare two builds of a real 32-bit RISC-V firmware with `matchmark builds`, and write down how many functions
get each answer and why the others get `unknown`.

## Done when

- The chosen firmware has an open licence, builds with the GCC used by the examples without downloading
  during the build, and contains at least 100 sized functions.
- Two builds with different compiler options are compared with `--claims`; a page under `docs/` names the
  source, licence, build commands, options and Matchmark version.
- The page counts each function category and each verdict, and groups `unknown` answers by reason; it says
  which cases were not compared.
- New work for the most frequent reasons is recorded as tasks, or existing tasks are linked. No program code
  or existing example answer changes.

## Notes

Many answers may be `unknown`. The counts of the reasons are the result. The page has every instruction that is
needed to make the two builds again without a network during the build.
