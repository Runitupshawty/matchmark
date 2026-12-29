/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-!
# Several numbers as one

Lean's kernel calculates with a large number quickly. So a run keeps all registers of a processor in one number.
-/

set_option autoImplicit false

namespace Matchmark.Prove

/-- `count` numbers of `width` bits as one number. The one at `first` has the lowest bits. -/
def joined {width : Nat} (part : Nat → BitVec width) : Nat → Nat → Nat
  | 0, _ => 0
  | count + 1, first => (part first).toNat + 2 ^ width * joined part count (first + 1)

/-- `all` with the lowest bits of `value` in the `width` bits from bit `place` on. -/
def replace (all place width value : Nat) : Nat :=
  all ^^^ ((((all >>> place) ^^^ value) % 2 ^ width) <<< place)

/--
A number that holds registers with the number of steps left in the lowest 64 bits. lean4lean, one of the judge's
checkers, looks up what it has calculated by the lowest 64 bits of a number. If they were the same at every
step, it would go through all earlier steps each time.
-/
def counted (registers n : Nat) : Nat :=
  registers ^^^ ((registers ^^^ n) % 2 ^ 64)

/-- What was put at a place comes out of it again. -/
theorem joined_at {width : Nat} (part : Nat → BitVec width) {count i : Nat} (first : Nat) (hi : i < count) :
    .ofNat width (joined part count first >>> (width * i)) = part (first + i) := by
  induction count generalizing first i with
  | zero => cases hi
  | succ count ih =>
    cases i with
    | zero =>
      refine BitVec.eq_of_toNat_eq ((Nat.add_mul_mod_self_left ..).trans ?_)
      exact Nat.mod_eq_of_lt (part first).isLt
    | succ i =>
      have next : joined part (count + 1) first >>> (width * (i + 1)) =
          joined part count (first + 1) >>> (width * i) := by
        rw [Nat.mul_succ, Nat.add_comm (width * i), Nat.shiftRight_add]
        refine congrArg (· >>> (width * i)) ((Nat.shiftRight_eq_div_pow ..).trans ?_)
        refine (Nat.add_mul_div_left _ _ (Nat.two_pow_pos width)).trans ?_
        rw [Nat.div_eq_of_lt (part first).isLt, Nat.zero_add]
      rw [next, ih (first + 1) (Nat.lt_of_succ_lt_succ hi), Nat.add_right_comm, Nat.add_assoc]

/-- The bits that `replace` writes. -/
theorem replace_inside (all value : Nat) {place width k i : Nat} (h : i + k ≤ width) :
    BitVec.ofNat k (replace all place width value >>> (place + i)) = .ofNat k (value >>> i) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have small : i + j < width := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj i) h
  simp [replace, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.add_assoc, small]

/-- `replace` leaves all other bits. -/
theorem replace_outside (all value : Nat) {place width k i : Nat} (h : i + k ≤ place ∨ place + width ≤ i) :
    BitVec.ofNat k (replace all place width value >>> i) = .ofNat k (all >>> i) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have other : ¬ (place ≤ i + j ∧ i + j - place < width) := by
    rintro ⟨low, high⟩
    cases h with
    | inl h => exact Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj i) h) low
    | inr h =>
      exact Nat.not_le.2 ((Nat.sub_lt_iff_lt_add' low).1 high) (Nat.le_trans h (Nat.le_add_right i j))
  have none : (decide (i + j ≥ place) && decide (i + j - place < width)) = false := by
    simpa using other
  simp only [replace, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, ← Bool.and_assoc, none, Bool.false_and, Bool.xor_false]

end Matchmark.Prove
