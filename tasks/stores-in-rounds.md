---
title: Prove rounds with stores with the SAT solver
milestone: 3
order: 148
status: done
needs: rounds-from-the-solver
size: medium
touches: Matchmark/Prove/Sat/Round.lean, Matchmark/Prove/Rounds.lean, Matchmark/Prove/Statement.lean, Tests/Rounds.lean, Tests/data/loops-in-step, docs/design/beyond-straight-line.md, docs/how-it-works.md
check: tools/check.sh
---

## Goal

Two loops in step that write memory in each round and have a branch inside should get `equivalent`. The proof from the
solver covers [loads only](../docs/design/beyond-straight-line.md#clauses-for-a-round), and the tactic proof covers
stores only without a branch inside the loop.

## Done when

- `matchmark compare` answers `equivalent` for two loops that copy a buffer and replace negative words by zero, with a
  branch in each loop.
- `Rounds.prove` proves the pair `Tests/data/loops-in-step/copy`.
- These do not get `equivalent`: a store of another value on one side, a store to another address, a store on one side
  only, and a load that reads what the store before it wrote but takes the old word.

## Notes

`Paths.legStep` in `Matchmark/Prove/Sat/Round.lean` ends the problem at a store. `Statement.Holds` already has the case
`sameMemory`: both sides have the same memory at the start of a round, which may not be that of the input.

If each side stores once in a round, the memories are the same afterwards if the address, the size and the value are.
A load behind a store may read what it wrote, so it needs a clause for addresses that overlap, or the problem has to
end there. Loads before the first store of their side read the memory at the start of the round.
