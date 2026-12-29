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

theorem bits_lit_pos (rows : Nat → BitVec 32) (row bit : Nat) (hb : bit < 32) :
    (bits rows).lit (64 * row + bit) = (rows row).getLsbD bit := by
  change ((rows ((64 * row + bit) / 64)).getLsbD ((64 * row + bit) % 32) ^^
    (64 * row + bit).testBit 5) = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h64 : (64 * row + bit) / 64 = row := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.lt_trans hb (by decide)), Nat.add_zero]
  have hmod : (64 * row + bit) % 32 = bit := by
    rw [show 64 * row = 32 * (2 * row) by rw [← Nat.mul_assoc], Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hsign : (64 * row + bit) / 2 ^ 5 % 2 = 0 := by
    change (64 * row + bit) / 32 % 2 = 0
    rw [show 64 * row = 32 * (2 * row) by rw [← Nat.mul_assoc], Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_mod_right]
  simp [h64, hmod, hsign]

theorem bits_lit_neg (rows : Nat → BitVec 32) (row bit : Nat) (hb : bit < 32) :
    (bits rows).lit (64 * row + (32 + bit)) = !(rows row).getLsbD bit := by
  change ((rows ((64 * row + (32 + bit)) / 64)).getLsbD ((64 * row + (32 + bit)) % 32) ^^
    (64 * row + (32 + bit)).testBit 5) = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h64 : (64 * row + (32 + bit)) / 64 = row := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : 32 + bit < 64), Nat.add_zero]
  have hmod : (64 * row + (32 + bit)) % 32 = bit := by
    rw [show 64 * row = 32 * (2 * row) by rw [← Nat.mul_assoc], Nat.mul_add_mod,
      Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  have hsign : (64 * row + (32 + bit)) / 2 ^ 5 % 2 = 1 := by
    change (64 * row + (32 + bit)) / 32 % 2 = 1
    rw [show 64 * row + (32 + bit) = 32 * (2 * row + 1) + bit by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.add_assoc],
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod]
  simp [h64, hmod, hsign]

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
  cases value
  · have hn : 64 * row + bit + 32 + i = 64 * row + (32 + (bit + i)) := by omega
    change (bits rows).lit (64 * row + bit + 32 + i) = true
    rw [hn, bits_lit_neg rows row (bit + i) hi, hv]
    rfl
  · change (bits rows).lit (64 * row + bit + 0 + i) = true
    rw [show 64 * row + bit + 0 + i = 64 * row + (bit + i) by omega,
      bits_lit_pos rows row (bit + i) hi, hv]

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
    | head => left; rw [Nat.testBit_shiftLeft, Nat.sub_self, decide_eq_true (Nat.le_refl _)]; rfl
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

/--
The first `2 ^ depth` families of a list, numbered from `start`. The kernel works out a half, and the clauses of
a family, when a proof asks for them, and then finds the same term again: the clauses of a long loop are many,
and a proof often needs few of them.
-/
noncomputable def ofList (depth : Nat) : (start : Nat) → List Family → Families :=
  depth.rec
    (fun _ fs => fs.rec (.leaf 0 0 0) fun f _ _ => .leaf f.count (Sat.clause f.fixed) (Sat.clause f.moving))
    (fun depth half start fs =>
      .node (Nat.add start (Nat.pow 2 depth)) (half start fs)
        (half (Nat.add start (Nat.pow 2 depth)) (fs.drop (Nat.pow 2 depth))))

theorem holds_ofList {rows : Nat → BitVec 32} (depth start : Nat) {fs : List Family}
    (h : ∀ f ∈ fs, f.Holds rows) (f i : Nat) :
    Sat.Holds (bits rows) ((ofList depth start fs).clause f i) := by
  induction depth generalizing start fs with
  | zero =>
    cases fs with
    | nil => exact holds_always _
    | cons a rest =>
      show Sat.Holds _ ((Nat.blt i a.count).rec always
        (Sat.clause a.fixed ||| (Sat.clause a.moving <<< i)))
      cases hi : Nat.blt i a.count
      · exact holds_always _
      · exact (h a (.head _)).clause (by simpa using hi)
  | succ depth ih =>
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

/-- A row in which only the bits of `most` can be one. -/
def within (row : Nat) (most : BitVec 32) : Known := { row, zeros := ~~~most }

theorem within_holds {rows : Nat → BitVec 32} {row : Nat} {most : BitVec 32}
    (h : ∀ i, (rows row).getLsbD i = true → most.getLsbD i = true) : (within row most).Holds rows := by
  refine fun i => ⟨fun zero => Bool.eq_false_iff.2 fun one => ?_, fun one => absurd one (by simp [within])⟩
  rw [within, BitVec.getLsbD_not, h i one] at zero
  exact absurd (Bool.and_eq_true_iff.1 zero).2 Bool.false_ne_true

/-- A row whose value is a multiple of `n`. If `n` is a power of two, the lowest bits are zero. -/
def multiple (row n : Nat) : Known :=
  { row, zeros := match (List.range 33).find? (fun k => n.beq (2 ^ k)) with
      | some k => .ofNat 32 (2 ^ k - 1)
      | none => 0#32 }

theorem multiple_holds {rows : Nat → BitVec 32} {row n : Nat} (h : (rows row).toNat % n = 0) :
    (multiple row n).Holds rows := by
  intro b
  refine ⟨fun hb => ?_, fun hb => by simp [multiple] at hb⟩
  cases hk : (List.range 33).find? (fun k => n.beq (2 ^ k)) with
  | none => simp [multiple, hk] at hb
  | some k =>
    have hf : n.beq (2 ^ k) = true := List.find?_some (p := fun j => n.beq (2 ^ j)) hk
    have hn : n = 2 ^ k := Nat.eq_of_beq_eq_true hf
    subst n
    simp only [multiple, hk] at hb
    have hb : b < 32 ∧ b < k := by simpa [BitVec.getLsbD_ofNat] using hb
    have low := congrArg (·.testBit b) h
    have low : (rows row).toNat.testBit b = false := by
      simpa [Nat.testBit_mod_two_pow, hb.2] using low
    exact low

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
  have heq : n = 64 * row + (n - 64 * row) := (Nat.add_sub_cancel' hr).symm
  rcases hn with hn | ⟨h32, hn⟩
  · have hb : n - 64 * row < 32 := BitVec.lt_of_getLsbD (x := zeros) hn
    rw [heq, bits_lit_pos rows row _ hb, (h _).1 hn]
  · have hb : n - 64 * row - 32 < 32 := BitVec.lt_of_getLsbD (x := ones) hn
    have hn' : n = 64 * row + (32 + (n - 64 * row - 32)) :=
      heq.trans (congrArg (64 * row + ·) (Nat.add_sub_cancel' h32).symm)
    rw [hn', bits_lit_neg rows row _ hb, (h _).2 hn]
    rfl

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
