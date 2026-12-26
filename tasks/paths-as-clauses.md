---
title: Follow code along all its ways and collect clauses
milestone: 3
order: 55
status: open
needs: branches-in-the-model, clauses-for-places, reuse-equal-results
size: medium
touches: Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Library.lean, Tests/Paths.lean, Tests/Main.lean
check: tools/check.sh
---

## Goal

Write the function that follows one piece of code through its branches and collects the clauses, and the
theorem behind it. It always goes on at the open place with the smallest index, as [the
design](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) says. The check and the search start to
use it in the next task, `prove-branches`.

## Done when

- The function goes through code with branches, jumps and more than one `ret`, with a limit on the number of
  steps. An instruction that calculates does what `step` in `Check.lean` does, and also uses earlier results
  again. A branch splits its place. A place that gets to the index of another one is joined with it. A `ret`
  leads to a place behind the last instruction.
- The theorem says for every input: with the right numbers in the new rows, all clauses are true, each
  place tells the truth about the run, and the run is at one of the places. It uses only the three standard
  axioms.
- A test takes three functions and 1,000 made-up inputs for each: an absolute value with a branch, an `if`
  with an `else`, and a function with two `ret`s. The right numbers make all clauses true. In the end there
  is one place, its guard is one, and its rows hold the registers that the model ends with.
- Another test turns the sign of one guard around, and some clause is false.
- Code without a branch gives the same clauses as `steps` in `Check.lean`.

## Notes

`Place.lean` has the pieces for a branch and for joining. New is the walk through the code.

These definitions compile. The state says what is known for all inputs, `Paths.Fits` what is true for one of
them:

```lean
/-- The first rows hold the numbers `vs`. What comes behind them is open. -/
def Starts (vs : List Word) (rows : Nat → Word) : Prop :=
  ∀ q < vs.length, rows q = vs.getD q 0#32

/-- The rows that hold `vs` and nothing behind them. -/
def numbers (vs : List Word) (q : Nat) : Word := vs.getD q 0#32

structure Paths where
  /-- the open places, the one with the smallest index first, and no two with the same index -/
  places : List Place
  /-- the number of rows so far -/
  next : Nat
  families : List Family
  known : List Known

structure Paths.Fits (s : Paths) (vs : List Word) (Here : Nat → Regs → Prop) : Prop where
  next : s.next = vs.length
  families : ∀ rows, Starts vs rows → ∀ f ∈ s.families, f.Holds rows
  known : ∀ rows, Starts vs rows → ∀ k ∈ s.known, k.Holds rows
  /-- places speak only about rows that are there -/
  inside : ∀ p ∈ s.places, p.guard.row < s.next ∧ p.guard.bit < 32 ∧ ∀ i : Reg, p.row i.toNat < s.next
  places : ∀ p ∈ s.places, p.Fits (numbers vs) Here
  /-- the run is at one of the places -/
  one : ∃ p ∈ s.places, p.guard.eval (numbers vs) = true
```

What is true for all rows that start with `vs` stays true when `vs` gets longer. So a step only has to look at
what it adds. If the function also says which numbers belong into the new rows, given the ones before, then
the theorem for a step is: from `s.Fits vs Here` follows `s'.Fits (vs ++ new (numbers vs)) Here`. The test uses
the same numbers.

`Here` is "the run that starts at instruction 0 with these registers gets to this instruction with those".

- The start is one place at index 0. Its guard is a literal that is always true, such as bit 0 of `x0` being
  zero.
- The earlier results speak about rows, so they are true at every place, no matter which way the run took.
- A run that goes past the last instruction has not returned. The function has to give up there, and not
  take it for a `ret`.
- `beq` and `bne` ask whether two rows are equal, `blt` and `bge` need `slt`, and `bltu` and `bgeu` need
  `sltu`.
