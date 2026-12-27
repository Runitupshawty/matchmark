---
title: Try out a draft of a model from Ghidra's files
milestone: 6
order: 30
status: open
needs:
size: medium
touches: docs/research, tasks
check: tools/check.sh links tasks
---

## Goal

Ghidra describes [many processors](https://github.com/NationalSecurityAgency/ghidra/tree/master/Ghidra/Processors)
in a language called [SLEIGH](https://ghidra.re/ghidra_docs/languages/html/sleigh). Find out whether such a
description can give a first draft of a model, and how good that draft is. Try it on RV32I: there the right
answers are recorded.

## Done when

- `docs/research/sleigh.md` says what the files contain, which licence they and the programs that read them have,
  and which processors of the [roadmap](../docs/roadmap.md) they cover.
- The ten arithmetic instructions of RV32I were run from the description, with the inputs in
  `Tests/data/execute.txt`. The page has the number of runs, each disagreement, and the commands to repeat it.
- It says which mistakes others found in these files, with links.
- It ends with a recommendation: is a draft worth it, compared with writing the model by hand? If so, new tasks
  say what to build.

## Notes

A draft is never the authority. A model made this way has to pass the same comparisons as one written by hand.
Others compared SLEIGH with real processors and
[found 125 mistakes](https://www.usenix.org/conference/usenixsecurity26/presentation/chesser).
[pypcode](https://github.com/angr/pypcode) reads the files from Python, which may save a lot of work.

People find this task through [issue 73](https://github.com/Runitupshawty/matchmark/issues/73). Write `Closes #73`
in the pull request.
