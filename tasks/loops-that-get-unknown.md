---
title: Answer unknown with a reason for loops the search cannot match
milestone: 3
order: 146
status: done
needs: loops-in-step-from-the-search
size: small
touches: Matchmark/Prove.lean, Matchmark/Prove/InStep.lean, Matchmark/Prove/Rounds.lean, Tests/InStep.lean, Tests/data/loops-in-step, docs/how-it-works.md
check: tools/check.sh
---

## Goal

[Some changes to loops](../docs/design/beyond-straight-line.md#what-gets-unknown) are not covered: one loop split in
two, two joined, work done in blocks, and rounds in another order. For these the answer should be `unknown`, and say
that the loops could not be matched.

## Done when

- A test for each of the four changes gets `unknown`, with a reason that names the start of each loop.
- None of them takes longer than the search for the in-step pair takes.
- `docs/how-it-works.md` lists the four changes.

## Notes

The pairs `one-loop-split`, `two-loops-joined`, `blocks-of-four` and `from-both-ends` in
[`Tests/data/loops-in-step`](../Tests/data/loops-in-step/README.md) are the four changes.

Small pairs of loops with a known answer are in the
[examples of llreve](https://github.com/mattulbrich/llreve/tree/68cb958c1c02177fa0db1965a8afd879a97c2fc4/reve/examples/loop).

`InStep.loops` says which side is not covered and why, and `InStep.unmatched` names the loops of both sides. `compare`
adds both to the reason of an `unknown` when a test run was too long for the search.
