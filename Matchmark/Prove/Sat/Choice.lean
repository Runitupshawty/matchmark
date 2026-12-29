/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Bitwise

/-! # Clauses for comparing rows, choosing between them, and combining individual bits -/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

/-- The literal with the opposite meaning. -/
def Lit.flip (l : Lit) : Lit := { l with value := !l.value }

/-- The truth value of a literal, including its sign. -/
def Lit.eval (rows : Nat → BitVec 32) (l : Lit) : Bool :=
  (rows l.row).getLsbD l.bit == l.value

theorem Lit.eval_flip (rows : Nat → BitVec 32) (l : Lit) : l.flip.eval rows = !l.eval rows := by
  simp only [Lit.eval, Lit.flip]
  cases (rows l.row).getLsbD l.bit <;> cases l.value <;> rfl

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

/--
If `g` is true, `w` is the number `a`; otherwise it is `b`. Only the bits in which `a` and `b` differ need
clauses, two for each. The others are known: see `choiceKnown`.
-/
def numberChoiceFamilies (g : Lit) (a b : BitVec 32) (w : Nat) : List Family :=
  (List.range 32).flatMap fun i => if a.getLsbD i = b.getLsbD i then [] else
    [{ count := 1, fixed := [g.flip, ⟨w, i, a.getLsbD i⟩] }, { count := 1, fixed := [g, ⟨w, i, b.getLsbD i⟩] }]

theorem numberChoiceFamilies_hold {rows : Nat → BitVec 32} {g : Lit} {a b : BitVec 32} {w : Nat}
    (hg : g.bit < 32) (h : rows w = if g.eval rows then a else b) :
    ∀ f ∈ numberChoiceFamilies g a b w, f.Holds rows := by
  intro f hf
  simp only [numberChoiceFamilies, List.mem_flatMap, List.mem_range] at hf
  obtain ⟨i, hi, hf⟩ := hf
  split at hf
  · cases hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  intro j hj
  left
  obtain ⟨gr, gb, gv⟩ := g
  rcases hf with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Lit.Holds,
      Lit.flip, Lit.eval, Nat.add_zero, hg, hi, true_and] at h ⊢ <;>
    rw [h] <;> by_cases hv : (rows gr).getLsbD gb = gv <;> simp [hv] <;> cases gv <;> simp_all

/-- The bits of a choice between the numbers `a` and `b` that are the same in both. -/
def choiceKnown (a b : BitVec 32) (w : Nat) : Known := { row := w, zeros := ~~~a &&& ~~~b, ones := a &&& b }

theorem choiceKnown_holds {rows : Nat → BitVec 32} {a b : BitVec 32} {w : Nat} {chosen : Bool}
    (h : rows w = if chosen then a else b) : (choiceKnown a b w).Holds rows := by
  intro i
  have hw : (rows w).getLsbD i = if chosen then a.getLsbD i else b.getLsbD i := by
    rw [h]; cases chosen <;> rfl
  simp only [choiceKnown, BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true, hw]
  constructor <;> intro hb <;> cases chosen <;> cases ha : a.getLsbD i <;> cases hb' : b.getLsbD i <;>
    simp_all

/-- Clauses for `out = a and b`. All three bits are literals. -/
def bitBothFamilies (a b out : Lit) : List Family :=
  [{ count := 1, fixed := [out.flip, a] },
   { count := 1, fixed := [out.flip, b] },
   { count := 1, fixed := [a.flip, b.flip, out] }]

theorem bitBothFamilies_hold {rows : Nat → BitVec 32} {a b out : Lit}
    (ha : a.bit < 32) (hb : b.bit < 32) (ho : out.bit < 32)
    (he : out.eval rows = (a.eval rows && b.eval rows)) :
    ∀ f ∈ bitBothFamilies a b out, f.Holds rows := by
  intro f hf
  simp [bitBothFamilies] at hf
  rcases hf with rfl | rfl | rfl <;>
    intro i hi <;> simp [Lit.Holds, Lit.flip, Lit.eval] at * <;>
    cases hva : (rows a.row).getLsbD a.bit <;> cases hsa : a.value <;>
    cases hvb : (rows b.row).getLsbD b.bit <;> cases hsb : b.value <;>
    cases hvo : (rows out.row).getLsbD out.bit <;> cases hso : out.value <;> simp_all

/-- Row `z` holds the differing bits; bit 0 of row `z + 1` says there are none. -/
def equalFamilies (x y z : Nat) : List Family :=
  xorFamilies x y z ++
    [{ count := 1, fixed := ⟨z + 1, 0, true⟩ :: (List.range 32).map fun bit => ⟨z, bit, true⟩ },
     { count := 32, fixed := [⟨z + 1, 0, false⟩], moving := [⟨z, 0, false⟩] }]

theorem equalFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat}
    (h0 : rows z = rows x ^^^ rows y) (h1 : rows (z + 1) = if rows x = rows y then 1#32 else 0#32) :
    (∀ f ∈ equalFamilies x y z, f.Holds rows) ∧
      Lit.eval rows ⟨z + 1, 0, true⟩ = decide (rows x = rows y) := by
  by_cases he : rows x = rows y
  · have hz : rows z = 0#32 := by simp [h0, he]
    have ho : rows (z + 1) = 1#32 := by simpa [he] using h1
    constructor
    · intro f hf
      simp only [equalFamilies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl
      · exact xorFamilies_hold h0 f hf
      · intro i hi
        left
        refine ⟨⟨z + 1, 0, true⟩, .head _, ?_⟩
        simp [Lit.Holds, ho]
      · intro i hi
        right
        refine ⟨⟨z, 0, false⟩, .head _, ?_⟩
        simp [Lit.Holds, hz, hi]
    · simp [Lit.eval, ho, he]
  · have ho : rows (z + 1) = 0#32 := by simpa [he] using h1
    have hz : rows z ≠ 0#32 := by
      intro h
      apply he
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hv := congrArg (fun v : BitVec 32 => v.getLsbD i) h
      simp [h0] at hv
      cases hx : (rows x).getLsbD i <;> cases hy : (rows y).getLsbD i <;> simp_all
    have hb : ∃ i, i < 32 ∧ (rows z).getLsbD i = true := by
      by_cases hn : ∃ i, i < 32 ∧ (rows z).getLsbD i = true
      · exact hn
      exfalso
      apply hz
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hfalse : (rows z).getLsbD i = false := by
        cases h : (rows z).getLsbD i <;> simp_all
      simp [hfalse]
    constructor
    · intro f hf
      simp only [equalFamilies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl
      · exact xorFamilies_hold h0 f hf
      · intro i hi
        obtain ⟨b, hb, hv⟩ := hb
        left
        refine ⟨⟨z, b, true⟩, ?_, ?_⟩
        · exact .tail _ (List.mem_map_of_mem (f := fun bit => (⟨z, bit, true⟩ : Lit)) (List.mem_range.2 hb))
        · simp [Lit.Holds, hb, hv]
      · intro i hi
        left
        refine ⟨⟨z + 1, 0, false⟩, .head _, ?_⟩
        simp [Lit.Holds, ho]
    · simp [Lit.eval, ho, he]

end Matchmark.Prove.Sat
