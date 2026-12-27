---
title: Remove the search that uses tactics
milestone: 2
order: 70
status: done
needs: settle-compiler-pairs
size: medium
touches: Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Symbolic.lean, Matchmark/Prove/Library.lean, lakefile.toml, Tests/Equivalent.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

When the proofs that use a SAT solver's steps cover all operations and conditions, the older way with
Lean's tactics (`withTactics` in `Matchmark/Prove/Equivalent.lean`) is only a second try. Remove it, so that
there is one way to understand and to improve.

## Done when

- `Symbolic.lean`, `withTactics` and what only they use are gone.
- No example and no compiler pair that had a verdict loses it.
- If a search ends without a verdict, the reason says what happened: the solver ran out of time,
  Lean's kernel ran out of time, or the model does not cover something, with the instruction.
- `docs/how-it-works.md` describes one way.

## Notes

If a pair needs the tactics, do not remove them. Write a task that settles this pair with clauses, add it
to `needs` here, and release this task.
