/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Index
import Matchmark.Trusted.RV32

/-!
# Sums

For each number that is a sum, a *total* says what it is the sum of: which rows, how many times each of them, and a
constant. A row that is a sum itself does not appear there, only the rows that it is the sum of. A number that is the
same in every run is a sum too, the one of no rows and a constant.

A total is one natural number with a place of 64 bits for each row. The lowest place has the constant, and place
`x + 1` says how many times row `x` is added. So the same sum has the same total, whichever way it was added up. To
add two sums, their totals are added. Lean's kernel does that in one step, no matter how many rows there are. A
place counts modulo `2 ^ 32`. Its upper half leaves room for what goes beyond that in one step.

This answers three questions without clauses:

- `(sp - 32) + 32` is in the row of `sp`, because `sp` is all that is left of the sum.
- `(a + b) + c` is in the row of `(c + a) + b`.
- `a + 1` and `a + 2` are not equal, because the same rows on both sides cancel out.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- Row `row` holds the number with this total. -/
structure Summed where
  row : Nat
  total : Nat

namespace Total

/-- What the lowest `n` places add up, where place `i` counts the number `f i`. -/
def sumOf (f : Nat → Word) : (n : Nat) → (total : Nat) → Word
  | 0, _ => 0#32
  | n + 1, t => .ofNat 32 t * f 0 + sumOf (fun i => f (i + 1)) n (t / 18446744073709551616)

/-- What a place counts: the lowest one ones, and the one above row `x` the number in row `x`. -/
def counted (rows : Nat → Word) : (place : Nat) → Word
  | 0 => 1#32
  | x + 1 => rows x

/-- The number with this total. There are 4,096 places. -/
def value (rows : Nat → Word) (t : Nat) : Word := sumOf (counted rows) 4096 t

/-- The lower half of the lowest `n` places. -/
def lower (n : Nat) : Nat := (18446744073709551616 ^ n - 1) / 18446744073709551615 * 4294967295

/-- The total of `a + k * b`, for a `k` below `2 ^ 32`. -/
def more (a k b : Nat) : Nat :=
  ((a &&& lower 4096) + k * (b &&& lower 4096)) &&& lower 4096

/-- The total of the number in row `x`. It is `none` if there is no place for this row. -/
def ofRow (sums : Index Summed) (x : Nat) : Option Nat :=
  match Index.first (fun s => s.row.beq x) (sums.get x) with
  | some s => some s.total
  | none => bif x.blt 4095 then some (18446744073709551616 ^ (x + 1)) else none

/-- The number with this total, if it is the same in every run. -/
def number (t : Nat) : Option Word := bif t.blt 18446744073709551616 then some (.ofNat 32 t) else none

/-- The total of a result, if it is a sum of the two numbers. `a` and `b` are their totals. -/
def result (op : Op) (a b : Option Nat) : Option Nat :=
  match op with
  | .add => a.bind fun a => b.map fun b => more a 1 b
  | .sub => a.bind fun a => b.map fun b => more a 4294967295 b
  | .sll => (b.bind number).bind fun n => a.map fun a => more 0 (2 ^ (n.toNat % 32)) a
  | .mul =>
    match b.bind number with
    | some n => a.map fun a => more 0 n.toNat a
    | none => (a.bind number).bind fun n => b.map fun b => more 0 n.toNat b
  | _ => none

/-- The `i` below `2 ^ bits` with `n = (2 ^ 64) ^ i`. If there is none, this is some other number. -/
def placeOf : (bits : Nat) → (n : Nat) → Nat
  | 0, _ => 0
  | bits + 1, n =>
    ready (18446744073709551616 ^ 2 ^ bits) fun half =>
      bif half.ble n then 2 ^ bits + placeOf bits (n / half) else placeOf bits n

/-- The row `x` below `2 ^ bits`, if it is all that this adds up, once. -/
def alone (bits : Nat) (t : Nat) : Option Nat :=
  ready (t / 18446744073709551616) fun n => ready (placeOf bits n) fun x =>
    bif x.blt 4095 && n.beq (18446744073709551616 ^ x) then some x else none

/--
A row that the number in row `x` is a constant away from, and that constant. This is one of the first 32 rows, if there
is one. Row 0 holds zero, and a known number counts from there.
-/
def origin (sums : Index Summed) (x : Nat) : Nat × Word :=
  match ofRow sums x with
  | some t =>
    match number t with
    | some value => (0, value)
    | none =>
      match alone 5 t with
      | some y => (y, .ofNat 32 t)
      | none => (x, 0#32)
  | none => (x, 0#32)

/-- What a total is found by. -/
def key (t : Nat) : Nat := t % 251

/-- A row that holds the number with this total. The table has only sums, and a single row is no sum. -/
def find (sums : Index Summed) (t : Nat) : Option Nat :=
  match Index.first (fun s => s.total.beq t) (sums.get (key t)) with
  | some s => some s.row
  | none =>
    -- the total of a single row is a power of two
    bif (t % 18446744073709551616).beq 0 && (t &&& (t - 1)).beq 0 then alone 12 t else none

/-- Whether a branch only asks if two numbers are equal. -/
def asksEqual : Branch → Bool
  | .eq | .ne => true
  | .lt | .ge | .ltu | .geu => false

/--
Whether a branch is taken, if this follows from the totals of its two numbers. The same rows on both sides cancel out,
if the branch asks whether the numbers are equal. Which one is smaller is known only if there are no rows.
-/
def decides (c : Branch) (s t : Nat) : Option Bool :=
  bif (s / 18446744073709551616).beq (t / 18446744073709551616) &&
      (asksEqual c || (s / 18446744073709551616).beq 0) then
    some (c.eval (.ofNat 32 s) (.ofNat 32 t))
  else none

/--
Two sums, with these totals, are equal if and only if this row holds this number. There is an answer if the first sum
is the second one, a constant and one more row: `a + n` and `a + 3` are equal if and only if `n` is 3.
-/
def meet (s t : Nat) : Option (Nat × Word) :=
  ready (more s 4294967295 t) fun rest => (alone 12 rest).map fun x => (x, -.ofNat 32 rest)

/-- The table, where row `z` holds one more sum. It is found by its row and by its total. -/
def learn (sums : Index Summed) (z t : Nat) : Index Summed := (sums.add ⟨z, t⟩ z).add ⟨z, t⟩ (key t)

/-! ## What a total comes to -/

variable {rows : Nat → Word}

theorem add_left_comm (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a, BitVec.add_assoc]

theorem swap_middle (a b c d : Word) : a + b + (c + d) = a + c + (b + d) := by
  rw [BitVec.add_assoc, add_left_comm b, ← BitVec.add_assoc]

/-- What goes beyond a place does not count in it. -/
theorem ofNat_place (n m : Nat) : BitVec.ofNat 32 (n + 18446744073709551616 * m) = .ofNat 32 n := by
  rw [BitVec.ofNat_add, BitVec.ofNat_mul]
  exact (congrArg (BitVec.ofNat 32 n + ·) (BitVec.zero_mul (x := .ofNat 32 m))).trans (BitVec.add_zero _)

theorem ofNat_mod (n : Nat) : BitVec.ofNat 32 (n % 4294967296) = .ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact Nat.mod_mod n (2 ^ 32))

theorem lower_succ (n : Nat) : lower (n + 1) = 4294967295 + 18446744073709551616 * lower n := by
  have ones : ∀ n, ∃ m, 18446744073709551616 ^ n = 1 + 18446744073709551615 * m := fun n => by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨1 + 18446744073709551616 * m, by rw [Nat.pow_succ, hm]; omega⟩
  obtain ⟨m, hm⟩ := ones n
  have hn : 18446744073709551616 ^ (n + 1) = 1 + 18446744073709551615 * (1 + 18446744073709551616 * m) := by
    rw [Nat.pow_succ, hm]; omega
  rw [lower, lower, hm, hn, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc]

theorem and_lower_succ (n a : Nat) :
    a &&& lower (n + 1) = a % 4294967296 + 18446744073709551616 * (a / 18446744073709551616 &&& lower n) := by
  have low : (a &&& lower (n + 1)) % 2 ^ 64 = a % 4294967296 := by
    rw [Nat.and_mod_two_pow, lower_succ, Nat.add_mul_mod_self_left]
    exact (Nat.and_two_pow_sub_one_eq_mod (a % 2 ^ 64) 32).trans (Nat.mod_mod_of_dvd a ⟨2 ^ 32, rfl⟩)
  have high : (a &&& lower (n + 1)) / 2 ^ 64 = (a / 18446744073709551616 &&& lower n) := by
    rw [Nat.and_div_two_pow, lower_succ, Nat.add_mul_div_left _ _ (by decide)]
    exact congrArg (a / 18446744073709551616 &&& ·) (Nat.zero_add _)
  have whole := Nat.mod_add_div (a &&& lower (n + 1)) (2 ^ 64)
  rw [low, high] at whole
  exact whole.symm

theorem sumOf_more (f : Nat → Word) (n a b : Nat) {k : Nat} (hk : k < 4294967296) :
    sumOf f n ((a &&& lower n) + k * (b &&& lower n)) = sumOf f n a + .ofNat 32 k * sumOf f n b := by
  induction n generalizing f a b with
  | zero => exact ((BitVec.zero_add _).trans (BitVec.mul_zero (x := .ofNat 32 k))).symm
  | succ n ih =>
    rw [and_lower_succ, and_lower_succ]
    generalize hr : a % 4294967296 + k * (b % 4294967296) = r
    generalize hu : (a / 18446744073709551616 &&& lower n) + k * (b / 18446744073709551616 &&& lower n) = u
    have small : r < 18446744073709551616 := by
      have := Nat.mul_le_mul (Nat.le_of_lt_succ hk) (Nat.le_of_lt_succ (Nat.mod_lt b (y := 4294967296) (by decide)))
      have := Nat.mod_lt a (y := 4294967296) (by decide)
      omega
    have both : a % 4294967296 + 18446744073709551616 * (a / 18446744073709551616 &&& lower n) +
        k * (b % 4294967296 + 18446744073709551616 * (b / 18446744073709551616 &&& lower n)) =
        r + 18446744073709551616 * u := by
      rw [← hr, ← hu, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm k, Nat.add_add_add_comm]
    have low : BitVec.ofNat 32 (r + 18446744073709551616 * u) = .ofNat 32 a + .ofNat 32 k * .ofNat 32 b := by
      rw [ofNat_place, ← hr, BitVec.ofNat_add, BitVec.ofNat_mul, ofNat_mod, ofNat_mod]
    have high : (r + 18446744073709551616 * u) / 18446744073709551616 = u := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt small, Nat.zero_add]
    rw [both, sumOf, high, low, ← hu, ih, sumOf, sumOf, BitVec.add_mul, BitVec.mul_assoc, swap_middle,
      ← BitVec.mul_add]

theorem sumOf_lower (f : Nat → Word) (n t : Nat) : sumOf f n (t &&& lower n) = sumOf f n t := by
  have h := sumOf_more f n t 0 (k := 0) (by decide)
  rw [Nat.zero_mul, Nat.add_zero] at h
  exact h.trans ((congrArg (sumOf f n t + ·) BitVec.zero_mul).trans (BitVec.add_zero _))

theorem value_more (a : Nat) {k : Nat} (hk : k < 4294967296) (b : Nat) :
    value rows (more a k b) = value rows a + .ofNat 32 k * value rows b := by
  unfold more value
  rw [sumOf_lower, sumOf_more _ _ _ _ hk]

theorem sumOf_zero (f : Nat → Word) (n : Nat) : sumOf f n 0 = 0#32 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact (congrArg (0#32 * f 0 + ·) (ih _)).trans ((BitVec.add_zero _).trans BitVec.zero_mul)

theorem value_zero : value rows 0 = 0#32 := sumOf_zero (counted rows) 4096

theorem sumOf_counted (n t : Nat) :
    sumOf (counted rows) (n + 1) t = .ofNat 32 t + sumOf rows n (t / 18446744073709551616) :=
  congrArg (· + sumOf rows n (t / 18446744073709551616)) (BitVec.mul_one (.ofNat 32 t))

/--
The lowest place of a total has the constant. The step for any `n` is a theorem of its own, as some proof checkers
would go through the places one by one if it was shown here for the number 4095.
-/
theorem value_eq (t : Nat) : value rows t = .ofNat 32 t + sumOf rows 4095 (t / 18446744073709551616) :=
  sumOf_counted 4095 t

theorem number_holds {t : Nat} {v : Word} (h : number t = some v) : value rows t = v := by
  unfold number at h
  cases small : t.blt 18446744073709551616 <;> rw [small] at h <;> cases h
  rw [value_eq, Nat.div_eq_of_lt (by simpa using small), sumOf_zero, BitVec.add_zero]

theorem value_toNat (v : Word) : value rows v.toNat = v := by
  rw [value_eq, Nat.div_eq_of_lt (Nat.lt_trans v.isLt (by decide)), sumOf_zero, BitVec.add_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem sumOf_place (f : Nat → Word) {n i : Nat} (hi : i < n) : sumOf f n (18446744073709551616 ^ i) = f i := by
  induction n generalizing f i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    cases i with
    | zero =>
      exact (congrArg (1#32 * f 0 + ·) (sumOf_zero _ n)).trans ((BitVec.add_zero _).trans (BitVec.one_mul _))
    | succ i =>
      have low : BitVec.ofNat 32 (18446744073709551616 ^ (i + 1)) = 0#32 := by
        have := ofNat_place 0 (18446744073709551616 ^ i)
        rwa [Nat.zero_add, Nat.mul_comm, ← Nat.pow_succ] at this
      rw [sumOf, low, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), ih _ (Nat.lt_of_succ_lt_succ hi)]
      exact (congrArg (· + _) BitVec.zero_mul).trans (BitVec.zero_add _)

theorem shift_eq_mul (x v : Word) : x <<< (v &&& 31#32) = .ofNat 32 (2 ^ (v.toNat % 32)) * x := by
  have amount : (v &&& 31#32).toNat = v.toNat % 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 5
  show x <<< (v &&& 31#32).toNat = _
  rw [amount, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  exact congrArg (· * x) (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]))

end Total

/-- That the row holds this number. -/
def Summed.Holds (s : Summed) (rows : Nat → Word) : Prop := rows s.row = Total.value rows s.total

namespace Total

/-! ## What the table says -/

variable {rows : Nat → Word} {sums : Index Summed}

theorem ofRow_holds (h : ∀ s ∈ sums, s.Holds rows) {x t : Nat} (ht : ofRow sums x = some t) :
    rows x = value rows t := by
  unfold ofRow at ht
  split at ht
  · rename_i s hf
    cases ht
    have ⟨same, there⟩ := Index.of_first hf
    have same : s.row = x := Nat.eq_of_beq_eq_true same
    exact same ▸ h s (Index.mem_of_mem_get there)
  · cases hx : x.blt 4095 <;> rw [hx] at ht <;> cases ht
    have hx : x < 4095 := by simpa using hx
    exact (sumOf_place (counted rows) (Nat.succ_lt_succ hx)).symm

theorem result_holds {op : Op} {v w : Word} {a b : Option Nat} {t : Nat} (h : result op a b = some t)
    (ha : ∀ t, a = some t → v = value rows t) (hb : ∀ t, b = some t → w = value rows t) :
    op.eval v w = value rows t := by
  unfold result at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    rw [value_more _ (by decide), ← ha s hs, ← hb t ht]
    exact congrArg (v + ·) (BitVec.one_mul _).symm
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    rw [value_more _ (by decide), ← ha s hs, ← hb t ht]
    show v - w = v + -1#32 * w
    rw [BitVec.neg_mul, BitVec.one_mul, BitVec.sub_eq_add_neg]
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨n, ⟨t, ht, hn⟩, s, hs, rfl⟩ := h
    have small : 2 ^ (n.toNat % 32) < 4294967296 :=
      Nat.pow_lt_pow_right (n := 32) (by decide) (Nat.mod_lt _ (by decide))
    rw [value_more _ small, ← ha s hs, hb t ht, number_holds hn, value_zero, BitVec.zero_add]
    exact shift_eq_mul ..
  · split at h
    · rename_i n hn
      obtain ⟨t, ht, hn⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [value_more _ n.isLt, ← ha s hs, hb t ht, number_holds hn, value_zero, BitVec.zero_add, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact BitVec.mul_comm ..
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨n, ⟨t, ht, hn⟩, s, hs, rfl⟩ := h
      rw [value_more _ n.isLt, ← hb s hs, ha t ht, number_holds hn, value_zero, BitVec.zero_add, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rfl
  · cases h

theorem alone_holds {bits t x : Nat} (hx : alone bits t = some x) : value rows t = rows x + .ofNat 32 t := by
  simp only [alone, ready_eq] at hx
  generalize placeOf bits (t / 18446744073709551616) = y at hx
  cases hy : y.blt 4095 && (t / 18446744073709551616).beq (18446744073709551616 ^ y) <;> rw [hy] at hx <;> cases hx
  simp only [Bool.and_eq_true, Nat.blt_eq] at hy
  rw [value_eq, Nat.eq_of_beq_eq_true hy.2, sumOf_place rows hy.1, BitVec.add_comm]

theorem origin_holds (h : ∀ s ∈ sums, s.Holds rows) (zero : rows 0 = 0#32) {x y : Nat} {plus : Word}
    (hx : origin sums x = (y, plus)) : rows x = rows y + plus := by
  unfold origin at hx
  split at hx
  · rename_i t ht
    split at hx
    · rename_i hn
      cases hx
      rw [ofRow_holds h ht, number_holds hn, zero, BitVec.zero_add]
    · split at hx
      · rename_i ha
        cases hx
        exact (ofRow_holds h ht).trans (alone_holds ha)
      · cases hx
        exact (BitVec.add_zero _).symm
  · cases hx
    exact (BitVec.add_zero _).symm

theorem find_holds (h : ∀ s ∈ sums, s.Holds rows) {t z : Nat} (hz : find sums t = some z) :
    rows z = value rows t := by
  unfold find at hz
  split at hz
  · rename_i s hs
    cases hz
    have ⟨same, there⟩ := Index.of_first hs
    have same : s.total = t := Nat.eq_of_beq_eq_true same
    exact same ▸ h s (Index.mem_of_mem_get there)
  · cases ht : (t % 18446744073709551616).beq 0 && (t &&& (t - 1)).beq 0 <;> rw [ht] at hz
    · cases hz
    · simp only [Bool.and_eq_true] at ht
      have zero : BitVec.ofNat 32 t = 0#32 := by
        rw [← Nat.mod_add_div t 18446744073709551616, Nat.eq_of_beq_eq_true ht.1]
        exact ofNat_place 0 _
      rw [alone_holds hz, zero, BitVec.add_zero]

theorem meet_holds {s t x : Nat} {v : Word} (h : meet s t = some (x, v)) :
    rows x = value rows s - value rows t + v := by
  rw [meet, ready_eq] at h
  obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have sum := alone_holds (rows := rows) hy
  rw [value_more _ (by decide), show BitVec.ofNat 32 4294967295 = -1#32 from rfl, BitVec.neg_mul, BitVec.one_mul,
    ← BitVec.sub_eq_add_neg] at sum
  rw [sum, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

theorem decides_holds {c : Branch} {s t : Nat} {taken : Bool} (h : decides c s t = some taken) :
    taken = c.eval (value rows s) (value rows t) := by
  unfold decides at h
  cases ok : (s / 18446744073709551616).beq (t / 18446744073709551616) &&
      (asksEqual c || (s / 18446744073709551616).beq 0) <;> rw [ok] at h <;> cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at ok
  have rest : asksEqual c = true ∨ sumOf rows 4095 (s / 18446744073709551616) = 0#32 :=
    ok.2.imp_right fun none' => by rw [Nat.eq_of_beq_eq_true none', sumOf_zero]
  rw [value_eq, value_eq t, ← Nat.eq_of_beq_eq_true ok.1]
  generalize sumOf rows 4095 (s / 18446744073709551616) = r at rest ⊢
  have cancel (v w : Word) : (v == w) = (v + r == w + r) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.add_left_inj]
  cases c with
  | eq => exact cancel _ _
  | ne => exact congrArg (!·) (cancel _ _)
  | lt | ge | ltu | geu =>
    rw [rest.resolve_left nofun, BitVec.add_zero, BitVec.add_zero]

/-- What is known of the sums stays true with one more. -/
theorem learn_holds (h : ∀ s ∈ sums, s.Holds rows) {z t : Nat} (new : rows z = value rows t) :
    ∀ s ∈ learn sums z t, s.Holds rows := fun s hs => by
  rcases Index.mem_add hs with rfl | hs
  · exact new
  · rcases Index.mem_add hs with rfl | hs
    · exact new
    · exact h s hs

end Total

end Matchmark.Prove.Sat
