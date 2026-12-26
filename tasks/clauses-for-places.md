---
title: Write clauses for a branch and for two ways that meet
milestone: 3
order: 52
status: open
needs: clauses-for-choices
size: medium
touches: Matchmark/Prove/Sat/Place.lean, Matchmark/Prove/Library.lean, Tests/Place.lean, Tests/Main.lean
check: tools/check.sh
---

## Goal

A proof about code with branches keeps a list of
[open places](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches), one for each way the
code can go. Write the three pieces that this needs, each with the theorem that its clauses are true: a bit
that says whether two numbers are equal, one place that becomes two, and two places that become one. The
processor model and the check stay as they are.

## Done when

- A place has the index of the next instruction, a guard, and the row of each register.
- One bit of a new row is one exactly if two other rows hold the same number. The results of `slt` and
  `sltu` already have such a bit, so every condition of a branch then has one.
- Splitting a place at a literal gives two places. The first guard is one if the run got here and the
  literal is true, the second if the run got here and it is false.
- Joining two places with the same index gives one place. Its guard is one if one of the two guards is. A
  register that is in the same row in both stays there, and each other one gets a new row.
- A theorem says for each piece: if the new rows hold the right numbers, the clauses are true. For joining
  it also says: if both places tell the truth about the run, the new one does too.
- `Tests/Place.lean` tries each piece on a few hundred made-up rows. All clauses are true for the right
  numbers, and some clause is false if one bit of a new row is wrong.
- The theorems use only the three standard axioms.

## Notes

These definitions compile, and joining passed such a test with 200 made-up rows. The two theorems are not
proved yet. `Choice.lean` has the clauses for single bits and for choosing between two rows.

```lean
structure Place where
  /-- the next instruction -/
  index : Nat
  /-- a bit that is one if the run got here -/
  guard : Lit
  /-- the row that holds what a register holds, if the run got here -/
  row : Nat → Nat

/-- If the guard of the place is one, then its rows hold registers of which `Here` is true. -/
def Place.Fits (p : Place) (rows : Nat → Word) (Here : Nat → Regs → Prop) : Prop :=
  p.guard.eval rows = true → ∃ r, Here p.index r ∧ ∀ i : Reg, rows (p.row i.toNat) = read r i

/-- Row `z` holds the bits in which `x` and `y` differ. Bit 0 of row `z + 1` is one if there are none. -/
def equalFamilies (x y z : Nat) : List Family :=
  xorFamilies x y z ++
    [{ count := 1, fixed := ⟨z + 1, 0, true⟩ :: (List.range 32).map fun bit => ⟨z, bit, true⟩ },
     { count := 32, fixed := [⟨z + 1, 0, false⟩], moving := [⟨z, 0, false⟩] }]

theorem equalFamilies_hold {rows : Nat → Word} {x y z : Nat}
    (h0 : rows z = rows x ^^^ rows y) (h1 : rows (z + 1) = if rows x = rows y then 1#32 else 0#32) :
    (∀ f ∈ equalFamilies x y z, f.Holds rows) ∧
      Lit.eval rows ⟨z + 1, 0, true⟩ = decide (rows x = rows y)

/-- The registers that are in different rows. -/
def Place.apart (p q : Place) : List Nat :=
  (List.range 32).filter fun i => p.row i != q.row i

/-- Two places with the same next instruction become one. Its new rows start at `z`. -/
def Place.join (p q : Place) (z : Nat) : Place × List Family :=
  let regs := p.apart q
  ({ index := p.index
     guard := ⟨z, 0, true⟩
     row := fun i => if regs.contains i then z + 1 + regs.idxOf i else p.row i },
   bitBothFamilies false p.guard q.guard ⟨z, 0, true⟩ ++
     regs.zipIdx.flatMap fun (i, k) => choiceFamilies p.guard (p.row i) (q.row i) (z + 1 + k))

/-- What `join` puts in the new rows. -/
def Place.joinRows (p q : Place) (rows : Nat → Word) : List Word :=
  (if p.guard.eval rows || q.guard.eval rows then 1#32 else 0#32) ::
    (p.apart q).map fun i => if p.guard.eval rows then rows (p.row i) else rows (q.row i)

theorem Place.join_holds {p q : Place} {z : Nat} {rows : Nat → Word} {Here : Nat → Regs → Prop}
    (hp : p.guard.bit < 32) (hq : q.guard.bit < 32) (same : p.index = q.index)
    (new : ∀ j < (p.joinRows q rows).length, rows (z + j) = (p.joinRows q rows).getD j 0#32) :
    (∀ f ∈ (p.join q z).2, f.Holds rows) ∧
      (p.join q z).1.guard.eval rows = (p.guard.eval rows || q.guard.eval rows) ∧
      (p.Fits rows Here → q.Fits rows Here → (p.join q z).1.Fits rows Here)
```

`Here` stands for "the run gets to this instruction with these registers". Leaving it open keeps this task
apart from the processor model.
