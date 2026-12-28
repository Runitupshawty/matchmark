/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Resolution

/-!
# Conditions about the bits of 32-bit numbers

Every 32-bit number that matters for a question gets a row: the registers at the start, each
result, each carry. A literal says that one bit of one row is one, or that it is zero.

What an operation does with its 32 bits looks the same for every bit. So the conditions come in
families: the clause for bit 0 is written down, and shifting it gives the others.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

/--
Literal `64 * row + bit` says that this bit of this row is one, and literal `64 * row + 32 + bit`
says that it is zero.
-/
def bits (rows : Nat → BitVec 32) : Truth where
  lit k := (rows (k / 64)).getLsbD (k % 32) ^^ k.testBit 5
  opposite k := by
    have h : (k ^^^ 32) / 64 = k / 64 := by
      have := Nat.shiftRight_xor_distrib (a := k) (b := 32) (i := 6)
      simpa [Nat.shiftRight_eq_div_pow] using this
    have h' : (k ^^^ 32) % 32 = k % 32 := by
      have := Nat.xor_mod_two_pow (a := k) (b := 32) (n := 5)
      simpa using this
    have h'' : (k ^^^ 32).testBit 5 = !k.testBit 5 := by
      rw [Nat.testBit_xor, show Nat.testBit 32 5 = true from rfl, Bool.xor_true]
    simp only [h, h', h'']
    cases (rows (k / 64)).getLsbD (k % 32) <;> cases k.testBit 5 <;> rfl

/-- Says that bit `bit` of row `row` is `value`. -/
structure Lit where
  row : Nat
  bit : Nat
  value : Bool
  deriving Repr, DecidableEq

namespace Lit

def number (l : Lit) : Nat := Nat.add (Nat.add (Nat.mul 64 l.row) l.bit) (cond l.value 0 32)

/-- What the literal says is true when it is moved up by `i` bits. -/
def Holds (rows : Nat → BitVec 32) (i : Nat) (l : Lit) : Prop :=
  l.bit + i < 32 ∧ (rows l.row).getLsbD (l.bit + i) = l.value

theorem Holds.lit {rows : Nat → BitVec 32} {i : Nat} {l : Lit} (h : l.Holds rows i) :
    (bits rows).lit (l.number + i) = true := by
  obtain ⟨row, bit, value⟩ := l
  obtain ⟨hi, hv⟩ := h
  simp only at hi hv
  show ((rows ((64 * row + bit + cond value 0 32 + i) / 64)).getLsbD
    ((64 * row + bit + cond value 0 32 + i) % 32) ^^
    (64 * row + bit + cond value 0 32 + i).testBit 5) = true
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases value
  · have h1 : (64 * row + bit + 32 + i) / 64 = row := by omega
    have h2 : (64 * row + bit + 32 + i) % 32 = bit + i := by omega
    have h3 : (64 * row + bit + 32 + i) / 2 ^ 5 % 2 = 1 := by omega
    simp [h1, h2, h3, hv]
  · have h1 : (64 * row + bit + i) / 64 = row := by omega
    have h2 : (64 * row + bit + i) % 32 = bit + i := by omega
    have h3 : (64 * row + bit + i) / 2 ^ 5 % 2 = 0 := by omega
    simp [h1, h2, h3, hv]

end Lit

/-- The clause that says one of these literals is true. -/
def clause (ls : List Lit) : Nat :=
  ls.foldr (fun l c => Nat.lor (Nat.shiftLeft 1 l.number) c) 0

theorem testBit_clause {ls : List Lit} {l : Lit} (h : l ∈ ls) : (clause ls).testBit l.number := by
  induction ls with
  | nil => cases h
  | cons a ls ih =>
    show ((1 <<< a.number) ||| clause ls).testBit l.number = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    cases h with
    | head => left; simp [Nat.one_shiftLeft]
    | tail _ h => right; exact ih h

/--
Clauses that look the same for every bit. Number `i`, for `i < count`, says that one of the `fixed`
literals is true, or one of the `moving` ones after moving it up by `i` bits.
-/
structure Family where
  count : Nat
  fixed : List Lit := []
  moving : List Lit := []
  deriving Repr

namespace Family

def Holds (rows : Nat → BitVec 32) (f : Family) : Prop :=
  ∀ i < f.count, (∃ l ∈ f.fixed, l.Holds rows 0) ∨ ∃ l ∈ f.moving, l.Holds rows i

theorem Holds.clause {rows : Nat → BitVec 32} {f : Family} (h : f.Holds rows) {i : Nat}
    (hi : i < f.count) :
    Sat.Holds (bits rows) (Sat.clause f.fixed ||| (Sat.clause f.moving <<< i)) := by
  rcases h i hi with ⟨l, hl, ht⟩ | ⟨l, hl, ht⟩
  · exact ⟨l.number, by simp [Nat.testBit_or, testBit_clause hl], ht.lit⟩
  · refine ⟨l.number + i, ?_, ht.lit⟩
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_clause hl]

end Family

/-- A family with only moving literals holds if one of them is true for each bit. -/
theorem holds_moving {rows : Nat → BitVec 32} {count : Nat} {moving : List Lit}
    (inside : ∀ l ∈ moving, l.bit + count ≤ 32)
    (h : ∀ i < count, ∃ l ∈ moving, (rows l.row).getLsbD (l.bit + i) = l.value) :
    Family.Holds rows { count, moving } := by
  intro i (hi : i < count)
  obtain ⟨l, hl, hv⟩ := h i hi
  exact .inr ⟨l, hl, by have := inside l hl; omega, hv⟩

/-- Families by number, in the form that the kernel computes with. -/
inductive Families
  | leaf (count fixed moving : Nat)
  | node (k : Nat) (l r : Families)

namespace Families

/-- Clause number `i` of family `f`. -/
noncomputable def clause (fs : Families) (f i : Nat) : Nat :=
  fs.rec (fun count fixed moving =>
      (Nat.blt i count).rec always (Nat.lor fixed (Nat.shiftLeft moving i)))
    (fun k _ _ l r => (Nat.blt f k).rec r l)

/-- Goes on with families after computing the first node. -/
noncomputable def force {α : Type} (fs : Families) (go : Families → α) : α :=
  fs.rec (fun count fixed moving => go (.leaf count fixed moving)) (fun k l r _ _ => go (.node k l r))

theorem force_eq {α : Type} (fs : Families) (go : Families → α) : fs.force go = go fs := by
  cases fs <;> rfl

/-- The first `2 ^ depth` families of a list, numbered from `start`. -/
noncomputable def ofList (depth : Nat) : (start : Nat) → List Family → Families :=
  depth.rec
    (fun _ fs => fs.rec (.leaf 0 0 0) fun f _ _ =>
      Sat.force f.count fun count => Sat.force (Sat.clause f.fixed) fun fixed =>
        Sat.force (Sat.clause f.moving) fun moving => .leaf count fixed moving)
    (fun depth half start fs =>
      (half start fs).force fun l =>
        (half (Nat.add start (Nat.pow 2 depth)) (fs.drop (Nat.pow 2 depth))).force fun r =>
          .node (Nat.add start (Nat.pow 2 depth)) l r)

theorem holds_ofList {rows : Nat → BitVec 32} (depth start : Nat) {fs : List Family}
    (h : ∀ f ∈ fs, f.Holds rows) (f i : Nat) :
    Sat.Holds (bits rows) ((ofList depth start fs).clause f i) := by
  induction depth generalizing start fs with
  | zero =>
    cases fs with
    | nil => exact holds_always _
    | cons a rest =>
      show Sat.Holds _ (Families.clause (Sat.force a.count fun count =>
        Sat.force (Sat.clause a.fixed) fun fixed =>
          Sat.force (Sat.clause a.moving) fun moving => .leaf count fixed moving) f i)
      simp only [Sat.force_eq]
      show Sat.Holds _ ((Nat.blt i a.count).rec always
        (Sat.clause a.fixed ||| (Sat.clause a.moving <<< i)))
      cases hi : Nat.blt i a.count
      · exact holds_always _
      · exact (h a (.head _)).clause (by simpa using hi)
  | succ depth ih =>
    show Sat.Holds _ (Families.clause ((ofList depth start fs).force fun l =>
      (ofList depth (start + 2 ^ depth) (fs.drop (2 ^ depth))).force fun r =>
        .node (start + 2 ^ depth) l r) f i)
    simp only [Families.force_eq]
    show Sat.Holds _ ((Nat.blt f (start + 2 ^ depth)).rec _ _)
    cases Nat.blt f (start + 2 ^ depth)
    · exact ih _ fun f hf => h f (List.mem_of_mem_drop hf)
    · exact ih _ h

end Families

/-- Bits of a row that are known: those set in `zeros` are zero, those set in `ones` are one. -/
structure Known where
  row : Nat
  zeros : BitVec 32 := 0#32
  ones : BitVec 32 := 0#32
  deriving Repr

namespace Known

def Holds (rows : Nat → BitVec 32) (k : Known) : Prop :=
  ∀ b, (k.zeros.getLsbD b = true → (rows k.row).getLsbD b = false) ∧
    (k.ones.getLsbD b = true → (rows k.row).getLsbD b = true)

/-- A row whose value is known. -/
def value (row : Nat) (v : BitVec 32) : Known := { row, zeros := ~~~v, ones := v }

theorem value_holds {rows : Nat → BitVec 32} {row : Nat} {v : BitVec 32} (h : rows row = v) :
    (value row v).Holds rows := by
  intro b
  subst h
  constructor
  · intro hb
    simp [value] at hb
    simpa [value] using hb.2
  · exact id

/-- A row whose value is a multiple of `n`. If `n` is a power of two, the lowest bits are zero. -/
def multiple (row n : Nat) : Known :=
  { row, zeros := if n.isPowerOfTwo then .ofNat 32 (n - 1) else 0#32 }

theorem multiple_holds {rows : Nat → BitVec 32} {row n : Nat} (h : (rows row).toNat % n = 0) :
    (multiple row n).Holds rows := by
  intro b
  refine ⟨fun hb => ?_, fun hb => by simp [multiple] at hb⟩
  by_cases power : n.isPowerOfTwo
  · simp only [multiple, power, ↓reduceIte] at hb
    obtain ⟨k, rfl⟩ := power
    have hb : b < 32 ∧ b < k := by simpa [BitVec.getLsbD_ofNat] using hb
    have low := congrArg (·.testBit b) h
    have low : (rows row).toNat.testBit b = false := by
      simpa [Nat.testBit_mod_two_pow, hb.2] using low
    exact low
  · simp [multiple, power] at hb

/-- The literals that are false because of what is known. -/
def falseLits (k : Known) : Nat :=
  Nat.shiftLeft (Nat.lor k.zeros.toNat (Nat.shiftLeft k.ones.toNat 32)) (Nat.mul 64 k.row)

theorem Holds.allFalse {rows : Nat → BitVec 32} {k : Known} (h : k.Holds rows) :
    AllFalse (bits rows) k.falseLits := by
  obtain ⟨row, zeros, ones⟩ := k
  intro n hn
  replace hn : ((zeros.toNat ||| (ones.toNat <<< 32)) <<< (64 * row)).testBit n = true := hn
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_or,
    Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hr, hn⟩ := hn
  show ((rows (n / 64)).getLsbD (n % 32) ^^ n.testBit 5) = false
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases hn with hn | ⟨h32, hn⟩
  · have hb : n - 64 * row < 32 := by
      have := BitVec.lt_of_getLsbD (x := zeros) hn
      omega
    have h1 : n / 64 = row := by omega
    have h2 : n % 32 = n - 64 * row := by omega
    have h3 : n / 2 ^ 5 % 2 = 0 := by omega
    rw [h1, h2, (h _).1 hn]
    simp [h3]
  · have hb : n - 64 * row - 32 < 32 := by
      have := BitVec.lt_of_getLsbD (x := ones) hn
      omega
    have h1 : n / 64 = row := by omega
    have h2 : n % 32 = n - 64 * row - 32 := by omega
    have h3 : n / 2 ^ 5 % 2 = 1 := by omega
    rw [h1, h2, (h _).2 hn]
    simp [h3]

/-- The literals that are false because of all that is known. -/
def allFalseLits (ks : List Known) : Nat := ks.foldr (fun k n => Nat.lor k.falseLits n) 0

theorem allFalse {rows : Nat → BitVec 32} {ks : List Known} (h : ∀ k ∈ ks, k.Holds rows) :
    AllFalse (bits rows) (allFalseLits ks) := by
  induction ks with
  | nil => intro n hn; simp [allFalseLits] at hn
  | cons a ks ih =>
    intro n hn
    replace hn : (a.falseLits ||| allFalseLits ks).testBit n = true := hn
    rw [Nat.testBit_or, Bool.or_eq_true] at hn
    exact hn.elim ((h a (.head _)).allFalse n) (ih (fun k hk => h k (.tail _ hk)) n)

end Known

end Matchmark.Prove.Sat
