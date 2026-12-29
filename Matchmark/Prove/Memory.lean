/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# What is stored comes back

Facts about `readMem` and `writeMem` in the processor model: a number that is stored comes back when it is
read from the same address, a store leaves all other bytes alone, and what is read depends on nothing but the
bytes at the address.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/-- Whether the registers meet every condition of the claim. Every input that counts does. -/
def _root_.Matchmark.Claim.Meets (c : Claim) (r : Regs) : Prop :=
  ∀ cond ∈ c.assume, cond.Holds r

theorem _root_.Matchmark.Claim.Allows.meets {c : Claim} {s : State} (h : c.Allows s) : c.Meets s.regs := h.1

/-- Two parts have no byte in common if neither one's first byte is in the other one. -/
theorem apart_iff (g h : Region) :
    (∀ address, ¬ (g.Has address 1 ∧ h.Has address 1)) ↔
      g.size = 0 ∨ h.size = 0 ∨
        (g.size ≤ (h.base - g.base).toNat ∧ h.size ≤ (g.base - h.base).toNat) := by
  unfold Region.Has
  constructor
  · intro none
    have first := none h.base
    have second := none g.base
    simp only [BitVec.sub_self] at first second
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at first second
    omega
  · intro cases address both
    obtain ⟨inG, inH⟩ := both
    rcases cases with empty | empty | ⟨left, right⟩
    · omega
    · omega
    · bv_omega

instance (r : Regs) (c : Cond) : Decidable (c.Holds r) := by
  cases c with
  | eq _ _ => unfold Cond.Holds; infer_instance
  | below _ _ => unfold Cond.Holds; infer_instance
  | multipleOf _ _ => unfold Cond.Holds; infer_instance
  | signed _ _ => unfold Cond.Holds; infer_instance
  | apart a b =>
    unfold Cond.Holds
    exact decidable_of_iff _ (apart_iff (a.region r) (b.region r)).symm

/-! ## Distances between addresses

`bv_omega` proves all of these in one step, but such proofs are long, and every checker reads them again for
every claim. -/

theorem add_sub_add (x a b : Word) : x + a - (x + b) = a - b := by
  rw [← BitVec.sub_sub, BitVec.add_comm x a, BitVec.add_sub_cancel]

theorem sub_split (p q r : Word) : p - r = p - q + (q - r) := by
  rw [BitVec.sub_eq_add_neg q r, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_eq_add_neg]

theorem add_next (a : Word) (k : Nat) : a + BitVec.ofNat 32 (k + 1) = a + 1#32 + BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 32 k), BitVec.add_assoc]

/-- Less than `n` more than `x - y` does not go past the last address, if `y` is at least `n` behind `x`. -/
theorem toNat_near_add {d x y : Word} {n : Nat} (near : d.toNat < n) (far : n ≤ (y - x).toNat) :
    (d + (x - y)).toNat = d.toNat + (x - y).toNat := by
  refine BitVec.toNat_add_of_lt ?_
  rw [show y - x = -(x - y) by rw [BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg],
    BitVec.toNat_neg] at far
  have small := (x - y).isLt
  generalize (x - y).toNat = e at *
  rcases Nat.eq_zero_or_pos e with rfl | pos
  · rw [Nat.sub_zero, Nat.mod_self] at far
    exact absurd (Nat.lt_of_lt_of_le near far) (Nat.not_lt_zero _)
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 32) pos)] at far
    exact Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_le near far)

theorem toNat_ofNat_near {n : Nat} (hn : n < 4) : (BitVec.ofNat 32 n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)))

theorem toNat_ofNat_lt {k n : Nat} (hk : k < n) : (BitVec.ofNat 32 k).toNat < n :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (BitVec.toNat_ofNat ..)) (Nat.mod_le ..)) hk

/-- An address that is not among the first `n` from `a` on is none of them. -/
theorem ne_of_far {a b : Word} {n k : Nat} (far : n ≤ (b - a).toNat) (hk : k < n) :
    b ≠ a + BitVec.ofNat 32 k := by
  rintro rfl
  rw [BitVec.add_comm, BitVec.add_sub_cancel] at far
  exact Nat.not_lt.2 far (toNat_ofNat_lt hk)

/--
The first `m` bytes from `a` on and the first `n` from `b` on have none in common, if neither address is just
behind the other.
-/
theorem ne_of_apart {a b : Word} {m n : Nat} (h : n ≤ (a - b).toNat) (h' : m ≤ (b - a).toNat) {k j : Nat}
    (hk : k < n) (hj : j < m) : b + BitVec.ofNat 32 k ≠ a + BitVec.ofNat 32 j := by
  refine ne_of_far ?_ hj
  rw [BitVec.add_comm b, show BitVec.ofNat 32 k + b - a = BitVec.ofNat 32 k + (b - a) by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc],
    toNat_near_add (toNat_ofNat_lt hk) h]
  exact Nat.le_trans h' (Nat.le_add_left ..)

/-! ## Reading and writing -/

/-- Reading one byte that was stored gets the lowest eight bits. -/
theorem read_write_one (m : Mem) (a v : Word) :
    readMem (writeMem m a v 1) a 1 = v &&& 0xff#32 := by
  simp [readMem, writeMem]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- Reading two bytes that were stored gets the lowest sixteen bits. -/
theorem read_write_two (m : Mem) (a v : Word) :
    readMem (writeMem m a v 2) a 2 = v &&& 0xffff#32 := by
  simp [readMem, writeMem]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  iterate 32 (rcases i with _ | i; · simp)
  omega

private theorem sub_lt_eight (i k : Nat) : i - k < 8 ↔ i < k + 8 := by omega

/-- Reading four bytes that were stored gets the whole number. -/
theorem read_write_four (m : Mem) (a v : Word) : readMem (writeMem m a v 4) a 4 = v := by
  have h2 : a + 1#32 + 1#32 ≠ a := by simp [BitVec.add_assoc]
  have h3 : a + 1#32 + 1#32 + 1#32 ≠ a := by simp [BitVec.add_assoc]
  have h32 : a + 1#32 + 1#32 + 1#32 ≠ a + 1#32 := by simp [BitVec.add_assoc]
  simp [readMem, writeMem, h2, h3, h32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  simp only [Nat.sub_sub, Nat.reduceAdd, sub_lt_eight]
  have hs (k : Nat) : i - k < 32 := Nat.lt_of_le_of_lt (Nat.sub_le ..) hi
  by_cases h8 : i < 8
  · simp [hi, h8]
  · by_cases h16 : i < 16
    · have h : 8 + (i - 8) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h8)
      simp [hi, h8, h16, h, hs]
    · by_cases h24 : i < 24
      · have h : 16 + (i - 16) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h16)
        simp [hi, h8, h16, h24, h, hs]
      · have h : 24 + (i - 24) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h24)
        simp [hi, h8, h16, h24, h, hs]

/-- Storing `n` bytes leaves all other bytes alone. -/
theorem write_other (m : Mem) (a v b : Word) (n : Nat)
    (h : ∀ k, k < n → b ≠ a + BitVec.ofNat 32 k) : writeMem m a v n b = m b := by
  induction n generalizing a v with
  | zero => rfl
  | succ n ih =>
    have h0 : b ≠ a := by simpa using h 0 (Nat.zero_lt_succ n)
    simp only [writeMem, ite_eq_right h0]
    apply ih
    intro k hk
    have hk' := h (k + 1) (Nat.succ_lt_succ hk)
    simp only [BitVec.ofNat_add] at hk'
    rw [BitVec.add_comm (BitVec.ofNat 32 k) 1#32, ← BitVec.add_assoc] at hk'
    exact hk'

/-- What is read depends on nothing but the bytes there. -/
theorem read_same {m m' : Mem} {a : Word} {n : Nat}
    (h : ∀ k < n, m (a + BitVec.ofNat 32 k) = m' (a + BitVec.ofNat 32 k)) :
    readMem m a n = readMem m' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : m a = m' a := by simpa using h 0 (Nat.zero_lt_succ n)
    have rest : readMem m (a + 1#32) n = readMem m' (a + 1#32) n := by
      refine ih fun k hk => ?_
      have := h (k + 1) (Nat.succ_lt_succ hk)
      rwa [add_next a k] at this
    simp only [readMem, first, rest]

/-- Every bit of a byte is one bit of what is read. -/
theorem read_byte (m : Mem) (a : Word) {n k i : Nat} (hn : n ≤ 4) (hk : k < n) (hi : i < 8) :
    (readMem m a n).getLsbD (8 * k + i) = (m (a + BitVec.ofNat 32 k)).getLsbD i := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    simp only [readMem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases k with
    | zero =>
      have : i < 32 := by omega
      simp [hi, this]
    | succ k =>
      have next := ih (a + 1#32) (k := k) (by omega) (by omega)
      rw [add_next a k, ← next]
      have inside : 8 * (k + 1) + i < 32 := by omega
      have behind : ¬ 8 * (k + 1) + i < 8 := by omega
      have less : 8 * (k + 1) + i - 8 = 8 * k + i := by omega
      have nothing : (m a).getLsbD (8 * (k + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [inside, behind, less, nothing]

/-- Bits behind the last byte are zero. -/
theorem read_high (m : Mem) (a : Word) {n i : Nat} (h : 8 * n ≤ i) : (readMem m a n).getLsbD i = false := by
  induction n generalizing a i with
  | zero => exact BitVec.getLsbD_zero
  | succ n ih =>
    have far : 8 ≤ i := Nat.le_trans (Nat.le_mul_of_pos_right 8 (Nat.succ_pos n)) h
    simp only [readMem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      ih _ (Nat.le_sub_of_add_le h), BitVec.getLsbD_of_ge (m a) i far, Bool.and_false, Bool.or_false]

/-- One byte, as a number. -/
theorem read_one (m : Mem) (a : Word) : readMem m a 1 = (m a).setWidth 32 :=
  (congrArg (· ||| (m a).setWidth 32) (BitVec.zero_shiftLeft 8)).trans BitVec.zero_or

/-- What is read is the first byte, and 256 times what is behind it. -/
theorem read_succ (m : Mem) (a : Word) (n : Nat) :
    readMem m a (n + 1) = (m a).setWidth 32 + 256#32 * readMem m (a + 1#32) n := by
  have apart : readMem m (a + 1#32) n <<< 8 &&& (m a).setWidth 32 = 0#32 := by
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h : i < 8
    · rw [decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_and]
    · rw [BitVec.getLsbD_of_ge (m a) i (Nat.le_of_not_lt h), Bool.and_false, Bool.and_false]
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ apart).symm.trans ?_
  rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

/-- Each byte that a store writes. -/
theorem write_at (m : Mem) (a v : Word) {n k : Nat} (hn : n ≤ 4) (hk : k < n) :
    writeMem m a v n (a + .ofNat 32 k) = .ofNat 8 (v.toNat >>> (8 * k)) := by
  induction n generalizing a v k with
  | zero => cases hk
  | succ n ih =>
    cases k with
    | zero =>
      rw [BitVec.add_zero]
      exact (ite_eq_left rfl).trans (BitVec.ofNat_toNat ..).symm
    | succ k =>
      have ne : a + .ofNat 32 (k + 1) ≠ a := fun e => by
        have zero := congrArg BitVec.toNat (BitVec.add_right_eq_self.1 e)
        rw [toNat_ofNat_near (Nat.lt_of_lt_of_le hk hn)] at zero
        cases zero
      refine (ite_eq_right ne).trans ?_
      rw [add_next a k, ih _ _ (Nat.le_of_succ_le hn) (Nat.lt_of_succ_lt_succ hk), BitVec.toNat_ushiftRight,
        ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]

/-! ## The bytes of a number -/

/-- Byte `k` of a number. The lowest one is byte 0. -/
def byteOf (v : Word) (k : Nat) : Word := v >>> (8 * k) &&& 255#32

theorem byteOf_bit (v : Word) (k i : Nat) :
    (byteOf v k).getLsbD i = (v.getLsbD (8 * k + i) && decide (i < 8)) := by
  have mask : (255#32).getLsbD i = (decide (i < 32) && decide (i < 8)) :=
    (BitVec.getLsbD_ofNat ..).trans (congrArg (decide (i < 32) && ·) (Nat.testBit_two_pow_sub_one 8 i))
  rw [byteOf, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask]
  by_cases h : i < 8
  · rw [decide_eq_true (Nat.lt_trans h (by decide)), Bool.true_and]
  · rw [decide_eq_false h, Bool.and_false]

/-- A byte is the lowest byte of itself. -/
theorem byteOf_byte (v : Word) (k : Nat) : byteOf (byteOf v k) 0 = byteOf v k := by
  refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
  rw [byteOf_bit, Nat.mul_zero, Nat.zero_add, byteOf_bit, Bool.and_assoc, Bool.and_self]

/-- The bytes of what is read are those in memory. -/
theorem byteOf_read (m : Mem) (a : Word) {n k : Nat} (hn : n ≤ 4) (hk : k < n) :
    byteOf (readMem m a n) k = (m (a + .ofNat 32 k)).setWidth 32 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [byteOf_bit, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  by_cases h : i < 8
  · rw [read_byte m a hn hk h, decide_eq_true h, Bool.and_true]
  · rw [decide_eq_false h, Bool.and_false, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

/-- The bytes that a store writes are those of the number. -/
theorem write_byte (m : Mem) (a v : Word) {n k : Nat} (hn : n ≤ 4) (hk : k < n) :
    (writeMem m a v n (a + .ofNat 32 k)).setWidth 32 = byteOf v k := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [write_at m a v hn hk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, byteOf_bit,
    decide_eq_true hi, Bool.true_and, Bool.and_comm]
  rfl

/-- If the same is read from up to four bytes, each of them is the same. -/
theorem same_bytes {m m' : Mem} {a b : Word} {n : Nat} (hn : n ≤ 4) (h : readMem m a n = readMem m' a n)
    (hb : (b - a).toNat < n) : m b = m' b := by
  have at_b : b = a + BitVec.ofNat 32 (b - a).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [at_b]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [← read_byte m a hn hb hi, ← read_byte m' a hn hb hi, h]

/-- Bytes keep their number when others are stored. -/
theorem read_write_apart (mem : Mem) {a b : Word} (v : Word) {m n : Nat} (h : n ≤ (a - b).toNat)
    (h' : m ≤ (b - a).toNat) : readMem (writeMem mem a v m) b n = readMem mem b n :=
  read_same fun _ hk => write_other _ _ _ _ _ fun _ hj => ne_of_apart h h' hk hj

end Matchmark.Prove
