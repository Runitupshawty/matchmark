---
title: Say which instructions no trial run reached
milestone: 5
order: 60
status: done
needs:
size: medium
touches: Matchmark/Prove, Matchmark/Prove.lean, Matchmark/Cli.lean, Tests, docs/claim-file.md
check: tools/check.sh
---

## Goal

`equivalent` can be proved and still say little about the code. A condition in the claim can shut out every input that
gets to the changed instructions, or `mayDiffer` can name every register that the code writes. Whoever wrote the claim
often does not notice. The answer should show both.

## Done when

- Below `equivalent`, the answer names the instructions of each side that no trial run got to, for example
  `No trial run got to instructions 4 to 7 of the right code.` Instructions are counted from 1, as in the reasons for
  `unknown`. The answer never says that no input gets there, because trial runs do not show that.
- If neither side writes anything that is compared, the answer says that. A store to memory that is compared counts. So
  does a write to `ra` or `lr`, because the return address is compared even if they may differ. An Arm claim that
  compares flags needs this line only if the code sets no flags either.
- The answer has neither line if every instruction was reached and something that is compared is written.
- The word, the exit code and the certificate stay the same. `--json` and `--markdown` have the same facts, and an
  answer from a kept proof has them too. `recheck` runs no trials, so its answer has only the line about what is
  written.
- Tests have a claim for each case: a condition that shuts out one side of a branch, all written registers in
  `mayDiffer`, and code that is reached completely.
- `docs/claim-file.md` says what the two lines mean and what to look at in the claim.

## Notes

`runPrepared` in `Matchmark/Prove/Different.lean` goes through the code by index, so it can record what it reached. Code
without branches and jumps is reached up to its first `ret`, or `bx lr` in Arm code. The instructions behind it are
never reached.

`watched` in `Question.of` has the compared registers that either side writes. The runs from before the search for a
proof are in `first` in `proposeRv`, and `Proposal.equivalent` has to bring the result along. For a kept proof nothing
is tried, so a short round of trials has to be made for this.

The number of trial runs in a second should stay about the same. Measure it before and after.

`Cli.lean` is trusted and needs an independent reading. "Used a kept proof" shows there how to add a line to the text,
to the JSON and to the Markdown of an answer.

Others have the same problem: [an issue of the Rust verifier Kani][kani] collects proofs that say little, and
[the manual of the C verifier CBMC][cbmc] warns that a check passes without a meaning if no input meets its conditions.

[kani]: https://github.com/model-checking/kani/issues/5035
[cbmc]: https://github.com/diffblue/cbmc/blob/3cb0fb7697b294db738cbc973e9279dae7930b30/doc/cprover-manual/modeling-assumptions.md
