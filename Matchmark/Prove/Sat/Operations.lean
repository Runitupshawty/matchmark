/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Bitwise
import Matchmark.Prove.Sat.Sum
import Matchmark.Prove.Sat.Shift
import Matchmark.Prove.Sat.Compare

/-!
# What the operations do with bits

For each operation: which numbers it puts in new rows (`opRows`: the result, then whatever helps to
describe it), the clauses about their bits (`opFamilies`), and the proof that these are true.

A product, a quotient and a remainder get no clauses, so the solver takes them for any number. That can only make a
proof fail. `simpler` gives the ones by a power of two as another operation that has clauses.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- `n` if the number is `2 ^ n` -/
def exponent (v : Word) : Option Nat :=
  let n := v.toNat.log2
  bif (2 ^ n).beq v.toNat then some n else none

/--
An operation and a number for its second place that always give the same as `op` with `v` there: a product with a power
of two is a shift to the left, the quotient is a shift to the right, and the remainder is made of the lowest bits.
-/
def simpler (op : Op) (v : Word) : Option (Op × Word) :=
  match op with
  | .mul => (exponent v).map fun n => (.sll, .ofNat 32 n)
  | .divu => (exponent v).map fun n => (.srl, .ofNat 32 n)
  | .remu => (exponent v).map fun _ => (.and, v - 1#32)
  | _ => none

/-- The number that `simpler` gives, or any other if it gives none. -/
def simplerNumber (op : Op) (v : Word) : Word := (simpler op v).elim 0#32 (·.2)

/-- What an operation puts in new rows: the result, then numbers that help to describe it. -/
def opRows (op : Op) (a b : Word) : List Word :=
  op.eval a b :: match op with
    | .sll => [BitVec.shiftLeftRec a b 0, BitVec.shiftLeftRec a b 1,
      BitVec.shiftLeftRec a b 2, BitVec.shiftLeftRec a b 3]
    | .srl => [BitVec.ushiftRightRec a b 0, BitVec.ushiftRightRec a b 1,
      BitVec.ushiftRightRec a b 2, BitVec.ushiftRightRec a b 3]
    | .sra => [BitVec.sshiftRightRec a b 0, BitVec.sshiftRightRec a b 1,
      BitVec.sshiftRightRec a b 2, BitVec.sshiftRightRec a b 3]
    | .add => [carries a b]
    -- `a - b` is the number that gives `a` when `b` is added
    | .sub => [carries (a - b) b]
    | .slt | .sltu => [a - b, carries (a - b) b]
    | .mul => [simplerNumber .mul b, simplerNumber .mul a]
    | .divu | .remu => [simplerNumber op b]
    | _ => []

theorem exponent_eq {v : Word} {n : Nat} (h : exponent v = some n) : n < 32 ∧ v.toNat = 2 ^ n := by
  unfold exponent at h
  cases same : (2 ^ v.toNat.log2).beq v.toNat <;> simp only [same] at h <;> cases h
  have same := Nat.eq_of_beq_eq_true same
  exact ⟨(Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [same]; exact v.isLt), same.symm⟩

theorem simpler_eq {op op' : Op} {v v' : Word} (h : simpler op v = some (op', v')) (a : Word) :
    op.eval a v = op'.eval a v' := by
  have amount {n : Nat} (hn : n < 32) : (BitVec.ofNat 32 n &&& 31#32).toNat = n := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
    exact (Nat.and_two_pow_sub_one_eq_mod n 5).trans (Nat.mod_eq_of_lt hn)
  have full {n : Nat} (hv : v.toNat = 2 ^ n) : v ≠ 0#32 := fun e => by
    have := Nat.pow_pos (n := n) (show 0 < 2 by decide)
    rw [e] at hv
    exact absurd hv (Nat.ne_of_lt this)
  cases op <;> try cases h
  all_goals
    obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨small, hv⟩ := exponent_eq hn
  · show a * v = a <<< (BitVec.ofNat 32 n &&& 31#32).toNat
    rw [amount small, BitVec.shiftLeft_eq_mul_twoPow]
    exact congrArg (a * ·) (BitVec.eq_of_toNat_eq (by
      rw [hv, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)]))
  · show (if v = 0#32 then _ else a.udiv v) = a >>> (BitVec.ofNat 32 n &&& 31#32).toNat
    rw [amount small, ite_eq_right (full hv)]
    exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hv]; exact BitVec.toNat_udiv)
  · show (if v = 0#32 then _ else a.umod v) = a &&& (v - 1#32)
    rw [ite_eq_right (full hv)]
    have less : (v - 1#32).toNat = 2 ^ n - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (hv ▸ Nat.pow_pos (by decide))), hv]; rfl
    exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, less, Nat.and_two_pow_sub_one_eq_mod, ← hv]; exact BitVec.toNat_umod)

/-- The number of rows, which does not depend on the values. -/
def opSize : Op → Nat
  | .sll | .srl | .sra => 5
  | .add | .sub | .divu | .remu => 2
  | .slt | .sltu | .mul => 3
  | _ => 1

theorem length_opRows (op : Op) (a b : Word) : (opRows op a b).length = opSize op := by
  cases op <;> rfl

/--
The clauses for `op` with its values in rows `x` and `y` and its new rows from `z` on. There are none about products,
quotients and remainders.
-/
def opFamilies (op : Op) (x y z : Nat) : Option (List Family × List Known) :=
  match op with
  | .add => some (adderFamilies x y (z + 1) z, adderKnown (z + 1))
  | .sub => some (adderFamilies z y (z + 1) x, adderKnown (z + 1))
  | .slt | .sltu => some (adderFamilies (z + 1) y (z + 2) x ++
      compareFamilies (op == .slt) x y (z + 1) (z + 2) z,
      adderKnown (z + 2) ++ compareKnown z)
  | .sll => some (leftFamilies x y z, [])
  | .srl => some (rightFamilies x y z, [])
  | .sra => some (signedFamilies x y z, [])
  | .xor => some (xorFamilies x y z, [])
  | .and => some (bothFamilies true x y z, [])
  | .or => some (bothFamilies false x y z, [])
  | .mul | .mulh | .mulhsu | .mulhu | .div | .divu | .rem | .remu => some ([], [])

theorem opFamilies_hold {op : Op} {x y z : Nat} {fs : List Family} {ks : List Known}
    {rows : Nat → Word} (h : opFamilies op x y z = some (fs, ks))
    (hz : ∀ j < opSize op, rows (z + j) = (opRows op (rows x) (rows y)).getD j 0#32) :
    (∀ f ∈ fs, f.Holds rows) ∧ ∀ k ∈ ks, k.Holds rows := by
  cases op <;> cases h
  case add =>
    have h0 : rows z = rows x + rows y := hz 0 (by decide)
    have h1 : rows (z + 1) = carries (rows x) (rows y) := hz 1 (by decide)
    exact ⟨adderFamilies_hold h0 h1, adderKnown_holds h1⟩
  case sub =>
    have h0 : rows z = rows x - rows y := hz 0 (by decide)
    have h1 : rows (z + 1) = carries (rows z) (rows y) := by
      rw [h0]
      exact hz 1 (by decide)
    exact ⟨adderFamilies_hold (by rw [h0, BitVec.sub_add_cancel]) h1, adderKnown_holds h1⟩
  case slt | sltu =>
    have hd : rows (z + 1) = rows x - rows y := hz 1 (by decide)
    have hc : rows (z + 2) = carries (rows (z + 1)) (rows y) := by
      rw [hd]
      exact hz 2 (by decide)
    have hs : rows x = rows (z + 1) + rows y := by rw [hd, BitVec.sub_add_cancel]
    have h0 := hz 0 (by decide)
    constructor
    · intro f hf
      simp only [List.mem_append] at hf
      rcases hf with hf | hf
      · exact adderFamilies_hold hs hc f hf
      · exact compareFamilies_hold hd hc h0 f hf
    · intro k hk
      simp only [List.mem_append] at hk
      rcases hk with hk | hk
      · exact adderKnown_holds hc k hk
      · exact compareKnown_holds h0 k hk
  case sll =>
    exact ⟨leftFamilies_hold (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
      (hz 3 (by decide)) (hz 4 (by decide)), by simp⟩
  case srl =>
    exact ⟨rightFamilies_hold (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
      (hz 3 (by decide)) (hz 4 (by decide)), by simp⟩
  case sra =>
    exact ⟨signedFamilies_hold (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
      (hz 3 (by decide)) (hz 4 (by decide)), by simp⟩
  case xor => exact ⟨xorFamilies_hold (hz 0 (by decide)), by simp⟩
  case and => exact ⟨andFamilies_hold (hz 0 (by decide)), by simp⟩
  case or => exact ⟨orFamilies_hold (hz 0 (by decide)), by simp⟩
  all_goals exact ⟨(fun _ hf => nomatch hf), fun _ hk => nomatch hk⟩

/-- Only bits of `mask` can be one in `a & mask`. -/
theorem within_mask {rows : Nat → Word} {z : Nat} {a mask : Word} (h : rows z = a &&& mask) :
    (Known.within z mask).Holds rows := by
  refine Known.within_holds fun i hi => ?_
  rw [h, BitVec.getLsbD_and] at hi
  exact (Bool.and_eq_true_iff.1 hi).2

/--
The clauses for `op`, with the numbers in rows `x` and `y` if they are the same in every run. A known number says
which bits of `x & y` are zero.
-/
def regFamilies (op : Op) (x y z : Nat) (a b : Option Word) : Option (List Family × List Known) :=
  match op with
  | .and => some (bothFamilies true x y z, (b.or a).elim [] fun mask => [.within z mask])
  | _ => opFamilies op x y z

theorem regFamilies_hold {op : Op} {x y z : Nat} {a b : Option Word} {fs : List Family} {ks : List Known}
    {rows : Nat → Word} (h : regFamilies op x y z a b = some (fs, ks))
    (ha : ∀ v, a = some v → rows x = v) (hb : ∀ v, b = some v → rows y = v)
    (hz : ∀ j < opSize op, rows (z + j) = (opRows op (rows x) (rows y)).getD j 0#32) :
    (∀ f ∈ fs, f.Holds rows) ∧ ∀ k ∈ ks, k.Holds rows := by
  cases op
  case and =>
    cases h
    have h0 : rows z = rows x &&& rows y := hz 0 (by decide)
    refine ⟨andFamilies_hold h0, fun k hk => ?_⟩
    match b, a with
    | some mask, _ =>
      cases List.mem_singleton.1 hk
      exact within_mask (hb mask rfl ▸ h0)
    | none, some mask =>
      cases List.mem_singleton.1 hk
      exact within_mask (ha mask rfl ▸ h0.trans (BitVec.and_comm ..))
    | none, none => cases hk
  all_goals
    simp only [regFamilies] at h
    exact opFamilies_hold h hz

/-! ## Operations with a number that is in the instruction -/

/-- What an operation puts in new rows if its second number is known. A shift by a known number needs no stages. -/
def immRows (op : Op) (a b : Word) : List Word :=
  match op with
  | .sll | .srl | .sra => [op.eval a b]
  | _ => opRows op a b

def immSize (op : Op) : Nat :=
  match op with
  | .sll | .srl | .sra => 1
  | _ => opSize op

theorem length_immRows (op : Op) (a b : Word) : (immRows op a b).length = immSize op := by
  cases op <;> rfl

/-- The clauses for `op` with the number `b`, which is in row `y`. -/
def immFamilies (op : Op) (x y z : Nat) (b : Word) : Option (List Family × List Known) :=
  let n := Nat.land b.toNat 31
  match op with
  | .sll => some (sameBits x 0 z n (32 - n), [.within z (0xffffffff#32 <<< n)])
  | .srl => some (sameBits x n z 0 (32 - n), [.within z (0xffffffff#32 >>> n)])
  | .sra => some (sameBits x n z 0 (32 - n) ++ signBits x z (32 - n) n, [])
  | _ => regFamilies op x y z none (some b)

theorem immFamilies_hold {op : Op} {x y z : Nat} {b : Word} {fs : List Family} {ks : List Known}
    {rows : Nat → Word} (h : immFamilies op x y z b = some (fs, ks)) (hy : rows y = b)
    (hz : ∀ j < immSize op, rows (z + j) = (immRows op (rows x) b).getD j 0#32) :
    (∀ f ∈ fs, f.Holds rows) ∧ ∀ k ∈ ks, k.Holds rows := by
  have small : Nat.land b.toNat 31 < 32 := Nat.and_lt_two_pow (n := 5) b.toNat (by decide)
  cases op
  case sll =>
    cases h
    have ⟨h1, h2⟩ := shiftLeft_rows small (hz 0 (by decide))
    exact ⟨h1, fun k hk => by cases List.mem_singleton.1 hk; exact h2⟩
  case srl =>
    cases h
    have ⟨h1, h2⟩ := shiftRight_rows small (hz 0 (by decide))
    exact ⟨h1, fun k hk => by cases List.mem_singleton.1 hk; exact h2⟩
  case sra =>
    cases h
    exact ⟨signedShiftRight_rows small (hz 0 (by decide)), fun _ hk => nomatch hk⟩
  all_goals
    subst hy
    simp only [immFamilies] at h
    exact regFamilies_hold h nofun (fun _ e => Option.some.inj e) hz

end Matchmark.Prove.Sat
