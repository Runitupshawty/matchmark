---
title: Design proofs for loops without a limit and write two by hand
milestone: 3
order: 140
status: open
needs: prove-memory
size: medium
touches: docs/design/beyond-straight-line.md, Tests, tasks
check: tools/check.sh
---

## Goal

A copy loop over a buffer of any length cannot be unrolled. Its proof uses a statement that connects both loops
and stays true from round to round. In the design, the search proposes it from test runs, and Lean checks it.
[The design](../docs/design/beyond-straight-line.md#loops-without-a-known-limit) has the outline. Write such
proofs by hand for two pairs, and turn them into a detailed design and tasks.

## Done when

- The judge accepts two proofs that are written by hand and hold for every length: one for two loops that add
  up a buffer in step, one with a counter and one with a moving pointer, and one for a loop that adds it up
  forward and one that does it backward. Tests hand both proofs to the judge, as `Tests/Judge.lean` does, so
  `tools/check.sh` checks them.
- The design says which parts of these proofs a program writes, which clauses the solver gets, where functions
  such as the sum of a range of elements are defined, and how the search proposes the connecting statement from
  test runs.
- The design names the changes to loops that are not covered and get `unknown`: one loop split in two, two
  joined, work done in blocks, and rounds in another order, except a sum that is taken from the other end.
- New task files cut this into pieces for one sitting each.

## Notes

Each proof also has to show that both loops end, because `equivalent` says that both return.

[Semantic program alignment](https://theory.stanford.edu/~aiken/publications/papers/pldi19.pdf) (sections 4.4 to 4.6)
has a recipe for the search:

- *Which rounds belong together*: `c1 * left - c2 * right = k` for a register on each side. c1 and c2 come from 1,
  2, 4, 8 and 16, one of them is 1, and k comes from the runs.
- *What is true there*: everything that all runs agree on. These are equations such as pointer = start + 4 *
  counter, also within one side, limits, remainders, and memory that is equal except in a few places. What the solver
  refutes is dropped until the rest holds.

Its proof shows that one side ends if the other one does, and not that both do.

[Counter](https://shubhanigupta.github.io/pubs/oopsla20.pdf) keeps the inputs that refute a guess and tries later
guesses on them.

Neither proves a change that puts an unlimited number of writes to memory into another order, as when loops that
write are split, joined, exchanged or cut into blocks. Counter does prove some split loops, for example in a sum
that only reads memory.

s2n-bignum has [such a proof][rel_loop] for two loops in step, written by hand in HOL Light.

Small pairs of loops with a known answer are in the [examples of llreve][llreve]. In `upcount`, the two versions
agree only for numbers that are not negative.

`Matchmark/Trusted/ClaimFile.lean` is trusted, so hints are read in another file.

[rel_loop]: https://github.com/awslabs/s2n-bignum/blob/8426974d94b1d64539658dffcba70ae8eca135f0/arm/tutorial/rel_loop.ml
[llreve]: https://github.com/mattulbrich/llreve/tree/68cb958c1c02177fa0db1965a8afd879a97c2fc4/reve/examples/loop
