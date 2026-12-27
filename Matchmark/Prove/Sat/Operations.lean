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
describe it), the clauses about their bits (`opFamilies`), and the proof that these are true. An
operation without clauses here is simply not covered, and claims that need it stay open.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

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
    | _ => []

/-- The number of rows, which does not depend on the values. -/
def opSize : Op → Nat
  | .sll | .srl | .sra => 5
  | .add | .sub => 2
  | .slt | .sltu => 3
  | _ => 1

theorem length_opRows (op : Op) (a b : Word) : (opRows op a b).length = opSize op := by
  cases op <;> rfl

/--
The clauses for `op` with its values in rows `x` and `y` and its new rows from `z` on. `none` means
that the operation is not covered yet.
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
  | .mul | .mulh | .mulhsu | .mulhu | .div | .divu | .rem | .remu => none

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

end Matchmark.Prove.Sat
