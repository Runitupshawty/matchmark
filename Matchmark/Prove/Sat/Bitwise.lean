/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Rows

/-! # The clauses for `xor`, `and` and `or`, and the proof that they are true -/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

/-- `z = x ^^^ y` -/
def xorFamilies (x y z : Nat) : List Family :=
  [false, true].flatMap fun p => [false, true].map fun q =>
    { count := 32, moving := [⟨x, 0, !p⟩, ⟨y, 0, !q⟩, ⟨z, 0, p ^^ q⟩] }

theorem xorFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat} (h : rows z = rows x ^^^ rows y) :
    ∀ f ∈ xorFamilies x y z, f.Holds rows := by
  intro f hf
  simp [xorFamilies] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
  · refine holds_moving (by simp) fun i _ => ?_
    simp [h]
    cases (rows x).getLsbD i <;> cases (rows y).getLsbD i <;> simp

/-- `z = x &&& y` for `value = true`, and `z = x ||| y` for `value = false` -/
def bothFamilies (value : Bool) (x y z : Nat) : List Family :=
  [{ count := 32, moving := [⟨z, 0, !value⟩, ⟨x, 0, value⟩] },
   { count := 32, moving := [⟨z, 0, !value⟩, ⟨y, 0, value⟩] },
   { count := 32, moving := [⟨x, 0, !value⟩, ⟨y, 0, !value⟩, ⟨z, 0, value⟩] }]

theorem andFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat} (h : rows z = rows x &&& rows y) :
    ∀ f ∈ bothFamilies true x y z, f.Holds rows := by
  intro f hf
  simp [bothFamilies] at hf
  rcases hf with rfl | rfl | rfl <;>
  · refine holds_moving (by simp) fun i _ => ?_
    simp [h]
    cases (rows x).getLsbD i <;> cases (rows y).getLsbD i <;> simp

theorem orFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat} (h : rows z = rows x ||| rows y) :
    ∀ f ∈ bothFamilies false x y z, f.Holds rows := by
  intro f hf
  simp [bothFamilies] at hf
  rcases hf with rfl | rfl | rfl <;>
  · refine holds_moving (by simp) fun i _ => ?_
    simp [h]
    cases (rows x).getLsbD i <;> cases (rows y).getLsbD i <;> simp

end Matchmark.Prove.Sat
