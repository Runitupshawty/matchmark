/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Choice
import Matchmark.Prove.Sat.Check

/-! # Clauses for open places in code with branches -/

set_option autoImplicit false

namespace Matchmark.Prove.Sat
open RV32

structure Place where
  /-- The next instruction. -/
  index : Nat
  /-- A bit that is one if the run got here. -/
  guard : Lit
  /-- The row holding a register, if the run got here. -/
  row : Nat → Nat

/-- If the guard is one, the rows hold registers for which `Here` is true. -/
def Place.Fits (p : Place) (rows : Nat → Word) (Here : Nat → Regs → Prop) : Prop :=
  p.guard.eval rows = true → ∃ r, Here p.index r ∧ ∀ i : Reg, rows (p.row i.toNat) = read r i

/-- Row `z` holds the differing bits; bit 0 of row `z + 1` says there are none. -/
def equalFamilies (x y z : Nat) : List Family :=
  xorFamilies x y z ++
    [{ count := 1, fixed := ⟨z + 1, 0, true⟩ :: (List.range 32).map fun bit => ⟨z, bit, true⟩ },
     { count := 32, fixed := [⟨z + 1, 0, false⟩], moving := [⟨z, 0, false⟩] }]

/-- A branch makes two places out of one. `c` says whether it is taken. -/
def Place.split (p : Place) (c : Lit) (taken next z : Nat) : Place × Place × List Family :=
  ({ p with index := taken, guard := ⟨z, 0, true⟩ },
   { p with index := next, guard := ⟨z + 1, 0, true⟩ },
   bitBothFamilies true p.guard c ⟨z, 0, true⟩ ++
     bitBothFamilies true p.guard c.flip ⟨z + 1, 0, true⟩)

/-- The registers that are in different rows. -/
def Place.apart (p q : Place) : List Nat :=
  (List.range 32).filter fun i => p.row i != q.row i

/-- Two places with the same next instruction become one. New rows start at `z`. -/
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

end Matchmark.Prove.Sat
