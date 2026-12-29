---
title: Match loops whose rounds go two to one or more
milestone: 3
order: 143
status: done
needs: loops-in-step-from-the-search
size: medium
touches: Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Loops.lean, examples, Matchmark/Prove/InStep.lean
check: tools/check.sh
---

## Goal

The search should match loops whose rounds go `c1` to `c2`, such as a loop that adds two words in each round
against one that adds one, and keep the inputs that refute a guess. [The design](../docs/design/beyond-straight-line.md#statements-from-test-runs)
says how it proposes the connecting statement.

## Done when

- The search takes from test runs how many rounds of each side go in a step, up to 16, and proves the statement from
  step to step.
- A loop that adds up a buffer two words at a time and one that adds it up one word at a time, with an even length
  in the claim, are `equivalent` in an example.
- When the solver refutes a statement, the input it names is kept and tried first on the next one. A test shows a
  statement that test runs agree on but that is false, and that the search drops it and still finds a proof.

## Notes

[Semantic program alignment](https://theory.stanford.edu/~aiken/publications/papers/pldi19.pdf), sections 4.4 to 4.6,
has the recipe. [Counter](https://shubhanigupta.github.io/pubs/oopsla20.pdf) keeps the refuting inputs.

`Statement.find` in `Matchmark/Prove/InStep.lean` takes one-to-one statements from runs: the rounds register,
linear values on each side and registers equal across the sides. It drops parts that a step from sampled states
breaks, and parts that Lean does not prove. `Rounds.refine` keeps the states that the solver names.

The rounds in a step come from the number of rounds that each side goes in every run. Matching a register on each side,
as `c1 * left - c2 * right = k`, finds the same pairs only where both sides have a counter or a pointer.
