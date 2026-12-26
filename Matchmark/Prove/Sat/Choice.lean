/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Rows

/-! # Clauses for choosing rows and combining individual bits -/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

/-- The literal with the opposite meaning. -/
def Lit.flip (l : Lit) : Lit := { l with value := !l.value }

/-- The truth value of a literal, including its sign. -/
def Lit.eval (rows : Nat → BitVec 32) (l : Lit) : Bool :=
  (rows l.row).getLsbD l.bit == l.value

/-- If `g` is true, `w` is `x`; otherwise it is `y`. -/
def choiceFamilies (g : Lit) (x y w : Nat) : List Family :=
  [{ count := 32, fixed := [g.flip], moving := [⟨x, 0, false⟩, ⟨w, 0, true⟩] },
   { count := 32, fixed := [g.flip], moving := [⟨x, 0, true⟩, ⟨w, 0, false⟩] },
   { count := 32, fixed := [g], moving := [⟨y, 0, false⟩, ⟨w, 0, true⟩] },
   { count := 32, fixed := [g], moving := [⟨y, 0, true⟩, ⟨w, 0, false⟩] }]

theorem choiceFamilies_hold {rows : Nat → BitVec 32} {g : Lit} {x y w : Nat}
    (hg : g.bit < 32) (h : rows w = if g.eval rows then rows x else rows y) :
    ∀ f ∈ choiceFamilies g x y w, f.Holds rows := by
  intro f hf
  simp [choiceFamilies] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    intro i hi <;>
    simp [Lit.Holds, Lit.flip, Lit.eval] at * <;>
    cases hv : (rows g.row).getLsbD g.bit <;> cases hs : g.value <;>
    simp_all <;> cases (rows x).getLsbD i <;> cases (rows y).getLsbD i <;> simp_all

/-- Clauses for `out = g and h` or `out = g or h`. All three bits are literals. -/
def bitBothFamilies (isAnd : Bool) (g h out : Lit) : List Family :=
  let a := if isAnd then g else g.flip
  let b := if isAnd then h else h.flip
  let z := if isAnd then out else out.flip
  [{ count := 1, fixed := [z.flip, a] },
   { count := 1, fixed := [z.flip, b] },
   { count := 1, fixed := [a.flip, b.flip, z] }]

theorem bitBothFamilies_hold {rows : Nat → BitVec 32} {isAnd : Bool} {g h out : Lit}
    (hg : g.bit < 32) (hh : h.bit < 32) (ho : out.bit < 32)
    (he : out.eval rows = if isAnd then g.eval rows && h.eval rows else g.eval rows || h.eval rows) :
    ∀ f ∈ bitBothFamilies isAnd g h out, f.Holds rows := by
  cases isAnd <;> intro f hf <;> simp [bitBothFamilies] at hf <;>
    rcases hf with rfl | rfl | rfl <;>
    intro i hi <;> simp [Lit.Holds, Lit.flip, Lit.eval] at * <;>
    cases hvg : (rows g.row).getLsbD g.bit <;> cases hsg : g.value <;>
    cases hvh : (rows h.row).getLsbD h.bit <;> cases hsh : h.value <;>
    cases hvo : (rows out.row).getLsbD out.bit <;> cases hso : out.value <;> simp_all

end Matchmark.Prove.Sat
