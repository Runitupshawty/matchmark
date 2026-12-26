/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Rows
import Matchmark.Trusted.RV32

/-!
# What the operations do with bits

For each operation: which numbers it puts in new rows (`Op.rows`: the result, then whatever helps
to describe it), the clauses about their bits (`Op.families`), and the proof that these are true.
An operation without clauses here is simply not covered, and claims that need it stay open.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- A family with only moving literals holds if one of them is true for each bit. -/
theorem holds_moving {rows : Nat → Word} {count : Nat} {moving : List Lit}
    (inside : ∀ l ∈ moving, l.bit + count ≤ 32)
    (h : ∀ i < count, ∃ l ∈ moving, (rows l.row).getLsbD (l.bit + i) = l.value) :
    Family.Holds rows { count, moving } := by
  intro i (hi : i < count)
  obtain ⟨l, hl, hv⟩ := h i hi
  exact .inr ⟨l, hl, by have := inside l hl; omega, hv⟩

/-- `z = x ^^^ y` -/
def xorFamilies (x y z : Nat) : List Family :=
  [false, true].flatMap fun p => [false, true].map fun q =>
    { count := 32, moving := [⟨x, 0, !p⟩, ⟨y, 0, !q⟩, ⟨z, 0, p ^^ q⟩] }

theorem xorFamilies_hold {rows : Nat → Word} {x y z : Nat} (h : rows z = rows x ^^^ rows y) :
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

theorem andFamilies_hold {rows : Nat → Word} {x y z : Nat} (h : rows z = rows x &&& rows y) :
    ∀ f ∈ bothFamilies true x y z, f.Holds rows := by
  intro f hf
  simp [bothFamilies] at hf
  rcases hf with rfl | rfl | rfl <;>
  · refine holds_moving (by simp) fun i _ => ?_
    simp [h]
    cases (rows x).getLsbD i <;> cases (rows y).getLsbD i <;> simp

theorem orFamilies_hold {rows : Nat → Word} {x y z : Nat} (h : rows z = rows x ||| rows y) :
    ∀ f ∈ bothFamilies false x y z, f.Holds rows := by
  intro f hf
  simp [bothFamilies] at hf
  rcases hf with rfl | rfl | rfl <;>
  · refine holds_moving (by simp) fun i _ => ?_
    simp [h]
    cases (rows x).getLsbD i <;> cases (rows y).getLsbD i <;> simp

/-- The carries of an addition: bit `i` is what bit `i` gets from the bits below it. -/
def carries (a b : Word) : Word := a ^^^ b ^^^ (a + b)

theorem carries_eq (a b : Word) {i : Nat} (h : i < 32) :
    (carries a b).getLsbD i = BitVec.carry i a b false := by
  simp only [carries, BitVec.getLsbD_xor, BitVec.getLsbD_add h]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl

theorem carries_zero (a b : Word) : (carries a b).getLsbD 0 = false := by
  rw [carries_eq a b (by decide), BitVec.carry_zero]

theorem carries_succ (a b : Word) {i : Nat} (h : i < 31) :
    (carries a b).getLsbD (1 + i) =
      Bool.atLeastTwo (a.getLsbD i) (b.getLsbD i) ((carries a b).getLsbD i) := by
  rw [Nat.add_comm, carries_eq a b (by omega), carries_eq a b (by omega), BitVec.carry_succ]

/-- `s = a + b`, with the carries in row `c` -/
def adderFamilies (a b c s : Nat) : List Family :=
  ([false, true].flatMap fun p => [false, true].flatMap fun q => [false, true].map fun r =>
    { count := 32, moving := [⟨a, 0, !p⟩, ⟨b, 0, !q⟩, ⟨c, 0, !r⟩, ⟨s, 0, p ^^ q ^^ r⟩] }) ++
  ([false, true].flatMap fun v => [(a, b), (a, c), (b, c)].map fun (x, y) =>
    { count := 31, moving := [⟨x, 0, !v⟩, ⟨y, 0, !v⟩, ⟨c, 1, v⟩] })

/-- No carry comes into the lowest bit. -/
def adderKnown (c : Nat) : List Known := [{ row := c, zeros := 1#32 }]

theorem adderFamilies_hold {rows : Nat → Word} {a b c s : Nat}
    (hs : rows s = rows a + rows b) (hc : rows c = carries (rows a) (rows b)) :
    ∀ f ∈ adderFamilies a b c s, f.Holds rows := by
  intro f hf
  have sum (i : Nat) : (rows s).getLsbD i =
      ((rows a).getLsbD i ^^ (rows b).getLsbD i ^^ (rows c).getLsbD i) := by
    rw [hc, carries, ← hs]
    simp only [BitVec.getLsbD_xor]
    cases (rows a).getLsbD i <;> cases (rows b).getLsbD i <;> cases (rows s).getLsbD i <;> rfl
  rw [adderFamilies, List.mem_append] at hf
  rcases hf with hf | hf <;> simp at hf
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine holds_moving (by simp) fun i _ => ?_
      simp [sum]
      cases (rows a).getLsbD i <;> cases (rows b).getLsbD i <;> cases (rows c).getLsbD i <;> simp
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine holds_moving (by simp) fun i hi => ?_
      have next := carries_succ (rows a) (rows b) hi
      rw [← hc] at next
      simp [next]
      cases (rows a).getLsbD i <;> cases (rows b).getLsbD i <;> cases (rows c).getLsbD i <;> simp

theorem adderKnown_holds {rows : Nat → Word} {a b c : Nat}
    (hc : rows c = carries (rows a) (rows b)) : ∀ k ∈ adderKnown c, k.Holds rows := by
  intro k hk
  simp [adderKnown] at hk
  subst hk
  intro i
  constructor
  · intro hi
    have : i = 0 := by simpa using hi
    subst this
    rw [hc, carries_zero]
  · intro hi
    simp at hi

/-- What an operation puts in new rows: the result, then numbers that help to describe it. -/
def opRows (op : Op) (a b : Word) : List Word :=
  op.eval a b :: match op with
    | .add => [carries a b]
    -- `a - b` is the number that gives `a` when `b` is added
    | .sub => [carries (a - b) b]
    | _ => []

/-- The number of rows, which does not depend on the values. -/
def opSize : Op → Nat
  | .add | .sub => 2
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
  | .xor => some (xorFamilies x y z, [])
  | .and => some (bothFamilies true x y z, [])
  | .or => some (bothFamilies false x y z, [])
  | _ => none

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
  case xor => exact ⟨xorFamilies_hold (hz 0 (by decide)), by simp⟩
  case and => exact ⟨andFamilies_hold (hz 0 (by decide)), by simp⟩
  case or => exact ⟨orFamilies_hold (hz 0 (by decide)), by simp⟩

end Matchmark.Prove.Sat
