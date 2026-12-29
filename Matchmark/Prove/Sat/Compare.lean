/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Sum

/-! # Clauses for comparisons -/

set_option autoImplicit false
namespace Matchmark.Prove.Sat
open RV32

private theorem lt_carry (m a b : Nat) (ha : a < m) (hb : b < m) :
    a < b ↔ m ≤ (m - b + a) % m + b := by
  by_cases h : a < b
  · have hlt : m - b + a < m := by
      have := Nat.add_lt_add_left h (m - b)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hb)] at this
    rw [Nat.mod_eq_of_lt hlt]
    have he : m - b + a + b = m + a := by
      rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_of_lt hb)]
    rw [he]
    exact ⟨fun _ => Nat.le_add_right m a, fun _ => h⟩
  · have hab : b ≤ a := Nat.le_of_not_gt h
    have he : m - b + a = m + (a - b) := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt hb), Nat.add_sub_assoc hab]
    have hlt : a - b < m := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hab]
    exact ⟨fun hn => False.elim (h hn), fun hn => False.elim (Nat.not_le_of_gt ha hn)⟩

theorem ult_carry (a b : Word) : a.ult b = BitVec.carry 32 (a - b) b false := by
  have hd := (a - b).isLt
  have hb := b.isLt
  have hsub := BitVec.toNat_sub a b
  simp only [BitVec.ult, BitVec.carry, Bool.toNat_false, Nat.add_zero,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hb, decide_eq_decide]
  rw [hsub]
  exact lt_carry _ _ _ a.isLt b.isLt

theorem ult_bits (a b : Word) :
    a.ult b = Bool.atLeastTwo ((a - b).getLsbD 31) (b.getLsbD 31)
      ((carries (a - b) b).getLsbD 31) := by
  rw [ult_carry, carries_eq _ _ (by decide)]
  exact BitVec.carry_succ 31 (a - b) b false

/-- A signed comparison is an unsigned one, turned around if the two signs differ. -/
private theorem signed_lt (a b : Word) : a.slt b = ((a.msb != b.msb) ^^ a.ult b) := by
  have neg (x : Word) : (x.toNat : Int) - (2 ^ 32 : Nat) < 0 := Int.sub_neg_of_lt (Int.ofNat_lt.2 x.isLt)
  have below (x y : Word) (hx : x.msb = false) (hy : y.msb = true) : x.toNat < y.toNat :=
    Nat.lt_of_lt_of_le (BitVec.toNat_lt_of_msb_false hx) (BitVec.le_toNat_of_msb_true hy)
  unfold BitVec.slt BitVec.ult
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond]
  cases ha : a.msb <;> cases hb : b.msb
  · exact (decide_eq_decide.2 Int.ofNat_lt).trans (Bool.false_xor _).symm
  · rw [decide_eq_true (below a b ha hb)]
    exact decide_eq_false (Int.not_lt.2 (Int.le_trans (Int.le_of_lt (neg b)) (Int.natCast_nonneg _)))
  · rw [decide_eq_false (Nat.lt_asymm (below b a hb ha))]
    exact decide_eq_true (Int.lt_of_lt_of_le (neg a) (Int.natCast_nonneg _))
  · have both : (a.toNat : Int) + -((2 ^ 32 : Nat) : Int) < b.toNat + -((2 ^ 32 : Nat) : Int) ↔ a.toNat < b.toNat :=
      (Int.add_lt_add_iff_right _).trans Int.ofNat_lt
    exact (decide_eq_decide.2 both).trans (Bool.false_xor _).symm

theorem slt_bits (a b : Word) :
    a.slt b = Bool.atLeastTwo (a.getLsbD 31) (!(b.getLsbD 31))
      ((carries (a - b) b).getLsbD 31) := by
  rw [signed_lt, ult_bits]
  have hsum : a.getLsbD 31 = ((a - b).getLsbD 31 ^^ b.getLsbD 31 ^^
      (carries (a - b) b).getLsbD 31) := by
    rw [carries, BitVec.sub_add_cancel]
    simp only [BitVec.getLsbD_xor]
    cases (a - b).getLsbD 31 <;> cases b.getLsbD 31 <;> cases a.getLsbD 31 <;> rfl
  change ((a.getLsbD 31 != b.getLsbD 31) ^^ _) = _
  rw [hsum]
  cases (a - b).getLsbD 31 <;> cases b.getLsbD 31 <;>
    cases (carries (a - b) b).getLsbD 31 <;> rfl

/-- Six clauses say that the result bit is the majority of the three input bits. -/
def compareFamilies (signed : Bool) (a b d c z : Nat) : List Family :=
  let x := if signed then a else d
  ([false, true].flatMap fun v => [(x, false, b, signed), (x, false, c, false),
      (b, signed, c, false)].map fun (p, pn, q, qn) =>
    { count := 1, moving := [⟨p, 31, !v ^^ pn⟩, ⟨q, 31, !v ^^ qn⟩, ⟨z, 0, v⟩] })

def compareKnown (z : Nat) : List Known := [{ row := z, zeros := 0xfffffffe#32 }]

theorem compareFamilies_hold {rows : Nat → Word} {signed : Bool} {a b d c z : Nat}
    (hd : rows d = rows a - rows b) (hc : rows c = carries (rows d) (rows b))
    (hz : rows z = if (if signed then (rows a).slt (rows b) else (rows a).ult (rows b))
      then 1#32 else 0#32) :
    ∀ f ∈ compareFamilies signed a b d c z, f.Holds rows := by
  have h : (rows z).getLsbD 0 = Bool.atLeastTwo
      ((rows (if signed then a else d)).getLsbD 31)
      ((rows b).getLsbD 31 ^^ signed) ((rows c).getLsbD 31) := by
    rw [hz, hc, hd]
    cases signed <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, hd]
    · rw [ult_bits]
      cases Bool.atLeastTwo ((rows a - rows b).getLsbD 31) ((rows b).getLsbD 31)
        ((carries (rows a - rows b) (rows b)).getLsbD 31) <;> rfl
    · rw [slt_bits]
      cases Bool.atLeastTwo ((rows a).getLsbD 31) (!(rows b).getLsbD 31)
        ((carries (rows a - rows b) (rows b)).getLsbD 31) <;> rfl
  intro f hf
  cases signed <;> simp [compareFamilies] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine holds_moving (by simp) fun i hi => ?_
  all_goals
    have hi' : i = 0 := by omega
    subst i
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true] at h
    clear hd hc hz
    simp
    cases ha : (rows a)[31] <;> cases hb : (rows b)[31] <;>
      cases hd : (rows d)[31] <;> cases hc : (rows c)[31] <;> simp_all [Bool.atLeastTwo]

theorem compareKnown_holds {rows : Nat → Word} {z : Nat} {v : Bool}
    (hz : rows z = if v then 1#32 else 0#32) :
    ∀ k ∈ compareKnown z, k.Holds rows := by
  intro k hk
  simp [compareKnown] at hk
  subst k
  intro i
  constructor
  · intro hi
    rw [hz]
    have hne : i ≠ 0 := by
      intro he
      subst i
      simp at hi
    cases v <;> simp [hne]
  · simp

end Matchmark.Prove.Sat
