/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Rows

/-! # Five stages for shifts

Each stage uses one of the low five bits of the amount. Lean's shift recurrences give the
same results as the processor's masked shifts.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

private theorem left_add (a : BitVec 32) (n m : Nat) : a <<< (n + m) = (a <<< n) <<< m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hm : i < m
  · have hnm : i < n + m := Nat.lt_of_lt_of_le hm (Nat.le_add_left m n)
    simp [hm, hnm]
  · have hmi : m ≤ i := Nat.le_of_not_gt hm
    have him : i - m < 32 := Nat.lt_of_le_of_lt (Nat.sub_le i m) hi
    simp only [hm, decide_false, Bool.not_false, Bool.true_and, him, decide_true]
    by_cases hn : i - m < n
    · have hnm : i < n + m := by omega
      simp [hn, hnm]
    · have hnm : ¬ i < n + m := by omega
      simp [hn, hnm, Nat.sub_sub, Nat.add_comm]

private theorem left_or {a y z : BitVec 32} (h : y &&& z = 0#32) :
    a <<< (y ||| z) = a <<< y <<< z := by
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.shiftLeft_eq', BitVec.toNat_add_of_and_eq_zero h,
    left_add]
  rfl

private theorem disjoint (b m n : BitVec 32) (h : m &&& n = 0#32) :
    (b &&& m) &&& (b &&& n) = 0#32 := by
  have he : (b &&& m) &&& (b &&& n) = (b &&& b) &&& (m &&& n) := by
    simp only [BitVec.and_assoc]
    rw [← BitVec.and_assoc m b n, BitVec.and_comm m b, BitVec.and_assoc]
  rw [he, h]
  simp

private theorem left_mask (a b m n : BitVec 32) (h : m &&& n = 0#32) :
    a <<< (b &&& (m ||| n)) = (a <<< (b &&& m)) <<< (b &&& n) := by
  rw [BitVec.and_or_distrib_left, left_or (disjoint b m n h)]

private theorem signed_mask (a b m n : BitVec 32) (h : m &&& n = 0#32) :
    a.sshiftRight' (b &&& (m ||| n)) = (a.sshiftRight' (b &&& m)).sshiftRight' (b &&& n) := by
  rw [BitVec.and_or_distrib_left, BitVec.sshiftRight'_or_of_and_eq_zero (disjoint b m n h)]

theorem shiftLeft_five (a b : BitVec 32) : a <<< (b &&& 31#32) = BitVec.shiftLeftRec a b 4 := by
  rw [show (31#32) = 15#32 ||| 16#32 by decide, left_mask _ _ _ _ (by decide)]
  rw [show (15#32) = 7#32 ||| 8#32 by decide, left_mask _ _ _ _ (by decide)]
  rw [show (7#32) = 3#32 ||| 4#32 by decide, left_mask _ _ _ _ (by decide)]
  rw [show (3#32) = 1#32 ||| 2#32 by decide, left_mask _ _ _ _ (by decide)]
  rfl

private theorem right_mask (a b m n : BitVec 32) (h : m &&& n = 0#32) :
    a >>> (b &&& (m ||| n)) = (a >>> (b &&& m)) >>> (b &&& n) := by
  rw [BitVec.and_or_distrib_left, BitVec.ushiftRight'_or_of_and_eq_zero (disjoint b m n h)]

theorem shiftRight_five (a b : BitVec 32) : a >>> (b &&& 31#32) = BitVec.ushiftRightRec a b 4 := by
  rw [show (31#32) = 15#32 ||| 16#32 by decide, right_mask _ _ _ _ (by decide)]
  rw [show (15#32) = 7#32 ||| 8#32 by decide, right_mask _ _ _ _ (by decide)]
  rw [show (7#32) = 3#32 ||| 4#32 by decide, right_mask _ _ _ _ (by decide)]
  rw [show (3#32) = 1#32 ||| 2#32 by decide, right_mask _ _ _ _ (by decide)]
  rfl

theorem signedShiftRight_five (a b : BitVec 32) : a.sshiftRight' (b &&& 31#32) = BitVec.sshiftRightRec a b 4 := by
  rw [show (31#32) = 15#32 ||| 16#32 by decide, signed_mask _ _ _ _ (by decide)]
  rw [show (15#32) = 7#32 ||| 8#32 by decide, signed_mask _ _ _ _ (by decide)]
  rw [show (7#32) = 3#32 ||| 4#32 by decide, signed_mask _ _ _ _ (by decide)]
  rw [show (3#32) = 1#32 ||| 2#32 by decide, signed_mask _ _ _ _ (by decide)]
  rfl

/-- When the selector has `enabled`, corresponding bits of two rows are equal. -/
def selectedEqual (selector bit : Nat) (enabled : Bool) (x xb z zb count : Nat) : List Family :=
  [ { count, fixed := [⟨selector, bit, !enabled⟩],
      moving := [⟨x, xb, false⟩, ⟨z, zb, true⟩] },
    { count, fixed := [⟨selector, bit, !enabled⟩],
      moving := [⟨x, xb, true⟩, ⟨z, zb, false⟩] } ]

theorem selectedEqual_hold {rows : Nat → BitVec 32} {selector bit x xb z zb count : Nat}
    {enabled : Bool} (hb : bit < 32) (hx : xb + count ≤ 32) (hz : zb + count ≤ 32)
    (h : (rows selector).getLsbD bit = enabled → ∀ i < count,
      (rows x).getLsbD (xb + i) = (rows z).getLsbD (zb + i)) :
    ∀ f ∈ selectedEqual selector bit enabled x xb z zb count, f.Holds rows := by
  intro f hf
  simp [selectedEqual] at hf
  rcases hf with rfl | rfl
  all_goals
    intro i hi
    change i < count at hi
    have hxb : xb + i < 32 := by omega
    have hzb : zb + i < 32 := by omega
    by_cases hs : (rows selector).getLsbD bit = enabled
    · have he := h hs i hi
      simp only [Lit.Holds, List.mem_cons]
      cases hxv : (rows x).getLsbD (xb + i) <;>
      cases hzv : (rows z).getLsbD (zb + i) <;> simp_all
    · simp only [Lit.Holds, List.mem_cons]
      cases enabled <;> cases hs' : (rows selector).getLsbD bit <;> simp_all

/-- When selected, the given range of bits is zero. -/
def selectedZero (selector bit z zb count : Nat) : List Family :=
  [{ count, fixed := [⟨selector, bit, false⟩], moving := [⟨z, zb, false⟩] }]

theorem selectedZero_hold {rows : Nat → BitVec 32} {selector bit z zb count : Nat}
    (hb : bit < 32) (hz : zb + count ≤ 32)
    (h : (rows selector).getLsbD bit = true → ∀ i < count,
      (rows z).getLsbD (zb + i) = false) :
    ∀ f ∈ selectedZero selector bit z zb count, f.Holds rows := by
  intro f hf
  simp [selectedZero] at hf
  subst f
  intro i hi
  change i < count at hi
  have hzb : zb + i < 32 := by omega
  by_cases hs : (rows selector).getLsbD bit = true
  · have he := h hs i hi
    right
    exact ⟨⟨z, zb, false⟩, by simp, hzb, he⟩
  · cases hs' : (rows selector).getLsbD bit <;> simp_all [Lit.Holds]

/-- The five clause families for one left shift stage. -/
def leftStage (amount k x z s : Nat) : List Family :=
  selectedEqual amount k false x 0 z 0 32 ++
  selectedEqual amount k true x 0 z s (32 - s) ++
  selectedZero amount k z 0 s

theorem leftStage_hold {rows : Nat → BitVec 32} {amount k x z s : Nat}
    (hk : k < 32) (hs : s ≤ 32)
    (h : rows z = if (rows amount).getLsbD k then rows x <<< s else rows x) :
    ∀ f ∈ leftStage amount k x z s, f.Holds rows := by
  intro f hf
  simp only [leftStage, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · apply selectedEqual_hold hk (by omega) (by omega) _ f hf
    intro hsel i hi
    simp [h, hsel]
  · apply selectedEqual_hold hk (by omega) (by omega) _ f hf
    intro hsel i hi
    have hzi : s + i < 32 := by omega
    simp only [h, hsel, ↓reduceIte, Nat.zero_add, BitVec.getLsbD_shiftLeft]
    simp [hzi, show ¬ s + i < s by omega]
  · apply selectedZero_hold hk (by omega) _ f hf
    intro hsel i hi
    have hi' : i < 32 := by omega
    simp [h, hsel, hi', hi]

private theorem leftStep0 (a b : BitVec 32) :
    BitVec.shiftLeftRec a b 0 = if b.getLsbD 0 then a <<< (1 : Nat) else a := by
  simp only [BitVec.shiftLeftRec_zero, BitVec.and_twoPow]
  split <;> simp [BitVec.shiftLeft_eq', BitVec.twoPow]

private theorem leftStep1 (a b : BitVec 32) :
    BitVec.shiftLeftRec a b 1 = if b.getLsbD 1 then BitVec.shiftLeftRec a b 0 <<< (2 : Nat) else BitVec.shiftLeftRec a b 0 := by
  rw [BitVec.shiftLeftRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.shiftLeft_eq', BitVec.twoPow, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul,
    Nat.reduceMod, BitVec.shiftLeft_zero]

private theorem leftStep2 (a b : BitVec 32) :
    BitVec.shiftLeftRec a b 2 = if b.getLsbD 2 then BitVec.shiftLeftRec a b 1 <<< (4 : Nat) else BitVec.shiftLeftRec a b 1 := by
  rw [BitVec.shiftLeftRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.shiftLeft_eq', BitVec.twoPow, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul,
    Nat.reduceMod, BitVec.shiftLeft_zero]

private theorem leftStep3 (a b : BitVec 32) :
    BitVec.shiftLeftRec a b 3 = if b.getLsbD 3 then BitVec.shiftLeftRec a b 2 <<< (8 : Nat) else BitVec.shiftLeftRec a b 2 := by
  rw [BitVec.shiftLeftRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.shiftLeft_eq', BitVec.twoPow, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul,
    Nat.reduceMod, BitVec.shiftLeft_zero]

private theorem leftStep4 (a b : BitVec 32) :
    BitVec.shiftLeftRec a b 4 = if b.getLsbD 4 then BitVec.shiftLeftRec a b 3 <<< (16 : Nat) else BitVec.shiftLeftRec a b 3 := by
  rw [BitVec.shiftLeftRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.shiftLeft_eq', BitVec.twoPow, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul,
    Nat.reduceMod, BitVec.shiftLeft_zero]

/-- Clauses for the five stages of a left shift. -/
def leftFamilies (x y z : Nat) : List Family :=
  leftStage y 0 x (z + 1) 1 ++ leftStage y 1 (z + 1) (z + 2) 2 ++
  leftStage y 2 (z + 2) (z + 3) 4 ++ leftStage y 3 (z + 3) (z + 4) 8 ++
  leftStage y 4 (z + 4) z 16

theorem leftFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat}
    (h0 : rows z = rows x <<< (rows y &&& 31#32))
    (h1 : rows (z + 1) = BitVec.shiftLeftRec (rows x) (rows y) 0)
    (h2 : rows (z + 2) = BitVec.shiftLeftRec (rows x) (rows y) 1)
    (h3 : rows (z + 3) = BitVec.shiftLeftRec (rows x) (rows y) 2)
    (h4 : rows (z + 4) = BitVec.shiftLeftRec (rows x) (rows y) 3) :
    ∀ f ∈ leftFamilies x y z, f.Holds rows := by
  have s0 : rows (z + 1) = if (rows y).getLsbD 0 then rows x <<< (1 : Nat) else rows x := by
    rw [h1, leftStep0]
  have s1 : rows (z + 2) = if (rows y).getLsbD 1 then rows (z + 1) <<< (2 : Nat) else rows (z + 1) := by
    rw [h2, h1, leftStep1]
  have s2 : rows (z + 3) = if (rows y).getLsbD 2 then rows (z + 2) <<< (4 : Nat) else rows (z + 2) := by
    rw [h3, h2, leftStep2]
  have s3 : rows (z + 4) = if (rows y).getLsbD 3 then rows (z + 3) <<< (8 : Nat) else rows (z + 3) := by
    rw [h4, h3, leftStep3]
  have s4 : rows z = if (rows y).getLsbD 4 then rows (z + 4) <<< (16 : Nat) else rows (z + 4) := by
    rw [h0, shiftLeft_five, h4, leftStep4]
  intro f hf
  simp only [leftFamilies, List.mem_append] at hf
  rcases hf with ((((hf | hf) | hf) | hf) | hf)
  · exact leftStage_hold (by decide) (by decide) s0 f hf
  · exact leftStage_hold (by decide) (by decide) s1 f hf
  · exact leftStage_hold (by decide) (by decide) s2 f hf
  · exact leftStage_hold (by decide) (by decide) s3 f hf
  · exact leftStage_hold (by decide) (by decide) s4 f hf

/-- When selected, each output bit agrees with one fixed input bit. -/
def selectedFixedEqual (selector bit x xb z zb count : Nat) : List Family :=
  [ { count, fixed := [⟨selector, bit, false⟩, ⟨x, xb, false⟩],
      moving := [⟨z, zb, true⟩] },
    { count, fixed := [⟨selector, bit, false⟩, ⟨x, xb, true⟩],
      moving := [⟨z, zb, false⟩] } ]

theorem selectedFixedEqual_hold {rows : Nat → BitVec 32} {selector bit x xb z zb count : Nat}
    (hb : bit < 32) (hx : xb < 32) (hz : zb + count ≤ 32)
    (h : (rows selector).getLsbD bit = true → ∀ i < count,
      (rows x).getLsbD xb = (rows z).getLsbD (zb + i)) :
    ∀ f ∈ selectedFixedEqual selector bit x xb z zb count, f.Holds rows := by
  intro f hf
  simp [selectedFixedEqual] at hf
  rcases hf with rfl | rfl
  all_goals
    intro i hi
    change i < count at hi
    have hzb : zb + i < 32 := by omega
    by_cases hs : (rows selector).getLsbD bit = true
    · have he := h hs i hi
      simp only [Lit.Holds, List.mem_cons]
      cases hxv : (rows x).getLsbD xb <;>
      cases hzv : (rows z).getLsbD (zb + i) <;> simp_all
    · simp only [Lit.Holds, List.mem_cons]
      cases hs' : (rows selector).getLsbD bit <;> simp_all

/-- The five clause families for one logical right shift stage. -/
def rightStage (amount k x z s : Nat) : List Family :=
  selectedEqual amount k false x 0 z 0 32 ++
  selectedEqual amount k true x s z 0 (32 - s) ++
  selectedZero amount k z (32 - s) s

theorem rightStage_hold {rows : Nat → BitVec 32} {amount k x z s : Nat}
    (hk : k < 32) (hs : s ≤ 32)
    (h : rows z = if (rows amount).getLsbD k then rows x >>> s else rows x) :
    ∀ f ∈ rightStage amount k x z s, f.Holds rows := by
  intro f hf
  simp only [rightStage, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · apply selectedEqual_hold hk (by omega) (by omega) _ f hf
    intro hsel i hi
    simp [h, hsel]
  · apply selectedEqual_hold hk (by omega) (by omega) _ f hf
    intro hsel i hi
    simp [h, hsel]
  · apply selectedZero_hold hk (by omega) _ f hf
    intro hsel i hi
    rw [h, hsel]
    simp only [↓reduceIte, BitVec.getLsbD_ushiftRight]
    apply BitVec.getLsbD_of_ge
    omega

/-- Arithmetic right shift fills the high bits with the sign bit. -/
def signedStage (amount k x z s : Nat) : List Family :=
  selectedEqual amount k false x 0 z 0 32 ++
  selectedEqual amount k true x s z 0 (32 - s) ++
  selectedFixedEqual amount k x 31 z (32 - s) s

theorem signedStage_hold {rows : Nat → BitVec 32} {amount k x z s : Nat}
    (hk : k < 32) (hs : s ≤ 32)
    (h : rows z = if (rows amount).getLsbD k then (rows x).sshiftRight s else rows x) :
    ∀ f ∈ signedStage amount k x z s, f.Holds rows := by
  intro f hf
  simp only [signedStage, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · apply selectedEqual_hold hk (by omega) (by omega) _ f hf
    intro hsel i hi
    simp [h, hsel]
  · apply selectedEqual_hold hk (by omega) (by omega) _ f hf
    intro hsel i hi
    have hsum : s + i < 32 := by omega
    have hi' : i < 32 := by omega
    rw [h, hsel]
    simp only [↓reduceIte, Nat.zero_add, BitVec.getLsbD_sshiftRight]
    simp [hsum, hi']
  · apply selectedFixedEqual_hold hk (by decide) (by omega) _ f hf
    intro hsel i hi
    have hsum : ¬s + (32 - s + i) < 32 := by omega
    have hi' : 32 - s + i < 32 := by omega
    rw [h, hsel]
    simp only [↓reduceIte, BitVec.getLsbD_sshiftRight]
    simp [hsum, hi', BitVec.msb_eq_getLsbD_last]

private theorem rightStep0 (a b : BitVec 32) :
    BitVec.ushiftRightRec a b 0 = if b.getLsbD 0 then a >>> (1 : Nat) else a := by
  rw [BitVec.ushiftRightRec_zero, BitVec.and_twoPow]
  split <;> simp only [BitVec.ushiftRight_eq', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.ushiftRight_zero]

private theorem rightStep1 (a b : BitVec 32) :
    BitVec.ushiftRightRec a b 1 = if b.getLsbD 1 then BitVec.ushiftRightRec a b 0 >>> (2 : Nat) else BitVec.ushiftRightRec a b 0 := by
  rw [BitVec.ushiftRightRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.ushiftRight_eq', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.ushiftRight_zero]

private theorem rightStep2 (a b : BitVec 32) :
    BitVec.ushiftRightRec a b 2 = if b.getLsbD 2 then BitVec.ushiftRightRec a b 1 >>> (4 : Nat) else BitVec.ushiftRightRec a b 1 := by
  rw [BitVec.ushiftRightRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.ushiftRight_eq', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.ushiftRight_zero]

private theorem rightStep3 (a b : BitVec 32) :
    BitVec.ushiftRightRec a b 3 = if b.getLsbD 3 then BitVec.ushiftRightRec a b 2 >>> (8 : Nat) else BitVec.ushiftRightRec a b 2 := by
  rw [BitVec.ushiftRightRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.ushiftRight_eq', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.ushiftRight_zero]

private theorem rightStep4 (a b : BitVec 32) :
    BitVec.ushiftRightRec a b 4 = if b.getLsbD 4 then BitVec.ushiftRightRec a b 3 >>> (16 : Nat) else BitVec.ushiftRightRec a b 3 := by
  rw [BitVec.ushiftRightRec_succ, BitVec.and_twoPow]
  split <;> simp only [BitVec.ushiftRight_eq', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.ushiftRight_zero]

private theorem signedStep0 (a b : BitVec 32) :
    BitVec.sshiftRightRec a b 0 = if b.getLsbD 0 then (a).sshiftRight 1 else a := by
  rw [BitVec.sshiftRightRec_zero_eq, BitVec.and_twoPow]
  split <;> simp only [BitVec.sshiftRight', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.sshiftRight_zero]

private theorem signedStep1 (a b : BitVec 32) :
    BitVec.sshiftRightRec a b 1 = if b.getLsbD 1 then (BitVec.sshiftRightRec a b 0).sshiftRight 2 else BitVec.sshiftRightRec a b 0 := by
  rw [BitVec.sshiftRightRec_succ_eq, BitVec.and_twoPow]
  split <;> simp only [BitVec.sshiftRight', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.sshiftRight_zero]

private theorem signedStep2 (a b : BitVec 32) :
    BitVec.sshiftRightRec a b 2 = if b.getLsbD 2 then (BitVec.sshiftRightRec a b 1).sshiftRight 4 else BitVec.sshiftRightRec a b 1 := by
  rw [BitVec.sshiftRightRec_succ_eq, BitVec.and_twoPow]
  split <;> simp only [BitVec.sshiftRight', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.sshiftRight_zero]

private theorem signedStep3 (a b : BitVec 32) :
    BitVec.sshiftRightRec a b 3 = if b.getLsbD 3 then (BitVec.sshiftRightRec a b 2).sshiftRight 8 else BitVec.sshiftRightRec a b 2 := by
  rw [BitVec.sshiftRightRec_succ_eq, BitVec.and_twoPow]
  split <;> simp only [BitVec.sshiftRight', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.sshiftRight_zero]

private theorem signedStep4 (a b : BitVec 32) :
    BitVec.sshiftRightRec a b 4 = if b.getLsbD 4 then (BitVec.sshiftRightRec a b 3).sshiftRight 16 else BitVec.sshiftRightRec a b 3 := by
  rw [BitVec.sshiftRightRec_succ_eq, BitVec.and_twoPow]
  split <;> simp only [BitVec.sshiftRight', BitVec.twoPow,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd,
    Nat.reducePow, Nat.reduceMul, Nat.reduceMod, BitVec.sshiftRight_zero]


/-- Clauses for the five stages of a right shift. -/
def rightFamilies (x y z : Nat) : List Family :=
  rightStage y 0 x (z + 1) 1 ++ rightStage y 1 (z + 1) (z + 2) 2 ++
  rightStage y 2 (z + 2) (z + 3) 4 ++ rightStage y 3 (z + 3) (z + 4) 8 ++
  rightStage y 4 (z + 4) z 16

theorem rightFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat}
    (h0 : rows z = rows x >>> (rows y &&& 31#32))
    (h1 : rows (z + 1) = BitVec.ushiftRightRec (rows x) (rows y) 0)
    (h2 : rows (z + 2) = BitVec.ushiftRightRec (rows x) (rows y) 1)
    (h3 : rows (z + 3) = BitVec.ushiftRightRec (rows x) (rows y) 2)
    (h4 : rows (z + 4) = BitVec.ushiftRightRec (rows x) (rows y) 3)
    : ∀ f ∈ rightFamilies x y z, f.Holds rows := by
  have s0 : rows (z + 1) = if (rows y).getLsbD 0 then rows x >>> (1 : Nat) else rows x := by
    rw [h1, rightStep0]
  have s1 : rows (z + 2) = if (rows y).getLsbD 1 then rows (z + 1) >>> (2 : Nat) else rows (z + 1) := by
    rw [h2, h1, rightStep1]
  have s2 : rows (z + 3) = if (rows y).getLsbD 2 then rows (z + 2) >>> (4 : Nat) else rows (z + 2) := by
    rw [h3, h2, rightStep2]
  have s3 : rows (z + 4) = if (rows y).getLsbD 3 then rows (z + 3) >>> (8 : Nat) else rows (z + 3) := by
    rw [h4, h3, rightStep3]
  have s4 : rows z = if (rows y).getLsbD 4 then rows (z + 4) >>> (16 : Nat) else rows (z + 4) := by
    rw [h0, shiftRight_five, h4, rightStep4]
  intro f hf
  simp only [rightFamilies, List.mem_append] at hf
  rcases hf with ((((hf | hf) | hf) | hf) | hf)
  · exact rightStage_hold (by decide) (by decide) s0 f hf
  · exact rightStage_hold (by decide) (by decide) s1 f hf
  · exact rightStage_hold (by decide) (by decide) s2 f hf
  · exact rightStage_hold (by decide) (by decide) s3 f hf
  · exact rightStage_hold (by decide) (by decide) s4 f hf

/-- Clauses for the five stages of a signed shift. -/
def signedFamilies (x y z : Nat) : List Family :=
  signedStage y 0 x (z + 1) 1 ++ signedStage y 1 (z + 1) (z + 2) 2 ++
  signedStage y 2 (z + 2) (z + 3) 4 ++ signedStage y 3 (z + 3) (z + 4) 8 ++
  signedStage y 4 (z + 4) z 16

theorem signedFamilies_hold {rows : Nat → BitVec 32} {x y z : Nat}
    (h0 : rows z = (rows x).sshiftRight' (rows y &&& 31#32))
    (h1 : rows (z + 1) = BitVec.sshiftRightRec (rows x) (rows y) 0)
    (h2 : rows (z + 2) = BitVec.sshiftRightRec (rows x) (rows y) 1)
    (h3 : rows (z + 3) = BitVec.sshiftRightRec (rows x) (rows y) 2)
    (h4 : rows (z + 4) = BitVec.sshiftRightRec (rows x) (rows y) 3)
    : ∀ f ∈ signedFamilies x y z, f.Holds rows := by
  have s0 : rows (z + 1) = if (rows y).getLsbD 0 then (rows x).sshiftRight 1 else rows x := by
    rw [h1, signedStep0]
  have s1 : rows (z + 2) = if (rows y).getLsbD 1 then (rows (z + 1)).sshiftRight 2 else rows (z + 1) := by
    rw [h2, h1, signedStep1]
  have s2 : rows (z + 3) = if (rows y).getLsbD 2 then (rows (z + 2)).sshiftRight 4 else rows (z + 2) := by
    rw [h3, h2, signedStep2]
  have s3 : rows (z + 4) = if (rows y).getLsbD 3 then (rows (z + 3)).sshiftRight 8 else rows (z + 3) := by
    rw [h4, h3, signedStep3]
  have s4 : rows z = if (rows y).getLsbD 4 then (rows (z + 4)).sshiftRight 16 else rows (z + 4) := by
    rw [h0, signedShiftRight_five, h4, signedStep4]
  intro f hf
  simp only [signedFamilies, List.mem_append] at hf
  rcases hf with ((((hf | hf) | hf) | hf) | hf)
  · exact signedStage_hold (by decide) (by decide) s0 f hf
  · exact signedStage_hold (by decide) (by decide) s1 f hf
  · exact signedStage_hold (by decide) (by decide) s2 f hf
  · exact signedStage_hold (by decide) (by decide) s3 f hf
  · exact signedStage_hold (by decide) (by decide) s4 f hf


end Matchmark.Prove.Sat
