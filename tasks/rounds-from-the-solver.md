---
title: Prove the rounds of two loops with the SAT solver
milestone: 3
order: 142
status: open
needs: loops-in-step-from-the-search
size: medium
touches: Matchmark/Prove/Loops.lean, Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Loops.lean, docs/design/beyond-straight-line.md
check: tools/check.sh
---

## Goal

The start, round and finish lemmas of a proof for loops should come from the SAT solver, as the proofs for code with
branches do. A loop body with many instructions and branches is then no harder than the same code without the loop.
[The design](../docs/design/beyond-straight-line.md#clauses-for-a-round) says which clauses the solver gets.

## Done when

- A lemma in `Matchmark/Prove` turns a solver's check that starts at the start of both loops, with rows built from
  the connecting statement, into the round lemma that `Returns.together` takes. The same holds for start and finish.
- The pair of [loops-in-step-from-the-search](loops-in-step-from-the-search.md) is proved this way, and so is a pair
  whose loop body has an `if` on each side.
- The pull request gives the judge's time for both, and for the in-step pair compares it with the tactic proof.

## Notes

The address of the word read in a round depends on the counter. The tables of
[calculated-addresses](calculated-addresses.md) have a known number of words, so a load from a buffer of any length
needs the clauses that the design describes instead.
