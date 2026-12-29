/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Total
import Matchmark.Trusted.RV32

/-!
# Exclusive or of bits

In checksums such as CRC-32, every bit of the result is the exclusive or of some bits of the input. A *mix* says which
ones: it is a constant, and for each bit of a row the number that joins the exclusive or if this bit is one.

Like a total, a mix is one natural number with a place for each of these numbers. A place has 32 bits. The lowest one
has the constant, and place `1 + 32 * x + b` is for bit `b` of row `x`. A row that is a mix itself does not appear
there, only the rows that it is a mix of. So the same mix is the same natural number, whichever way it was calculated.
Lean's kernel does an exclusive or of two mixes, a shift, or an `and` with a constant in a few steps, no matter how many
places there are.

With this, eight rounds of CRC-32 that take one bit each end up in the same row as one lookup in a table of 256 words.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat.Mix

open RV32

/-- There are places for the bits of so many rows. -/
def limit : Nat := 512

/-- In each of the lowest `n` places the number `c`. -/
def every (n c : Nat) : Nat := (4294967296 ^ n - 1) / 4294967295 * c

/--
The last row that this is a mix of, if it is a mix of rows. It is found by halves: `Nat.log2` takes Lean's kernel many
seconds and gigabytes for a number of this size.
-/
def lastRow (t : Nat) : Nat := ready (t >>> 32) fun n => Total.placeOf 13 n / 16

/-- So many places have room for all of a mix. -/
def places (t : Nat) : Nat :=
  ready (32 * lastRow t + 33) fun n => bif t.blt (4294967296 ^ n) then n else t.log2 / 32 + 1

theorem lt_places (t : Nat) : t < 4294967296 ^ places t := by
  rw [places, ready_eq]
  cases h : t.blt (4294967296 ^ (32 * lastRow t + 33)) with
  | true => simpa using h
  | false =>
    refine Nat.lt_of_lt_of_le Nat.lt_log2_self ?_
    rw [Bool.cond_false, show 4294967296 = 2 ^ 32 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- What a mix is found by. -/
def key (t : Nat) : Nat := t % 251

/-- The mix of `v &&& c`. -/
def masked (t c : Nat) : Nat := t &&& every (places t) c

/-- The mix of the number that is `c` if bit `b` of `v` is one, and otherwise zero. -/
def spread (t b c : Nat) : Nat := ((t >>> b) &&& every (places t) 1) * c

/-- One in place `b`, shifted to bit `b`, for each `b` below 32 -/
def diagonal : Nat := (2 ^ 1056 - 1) / (2 ^ 33 - 1)

/-- The mix of the number in row `x`. -/
def single (x : Nat) : Nat := diagonal <<< (32 + 1024 * x)

/-- The row `x`, if this is the mix of nothing but the number in it. -/
def alone (t : Nat) : Option Nat :=
  ready (lastRow t) fun x => bif x.blt limit && t.beq (single x) then some x else none

/-- The mix of the number in row `x`, if it is below 256. -/
def lowByte (x : Nat) : Nat := masked (single x) 255

/-- The number that is the same in every run, if the mix has no bits of rows. -/
def number (t : Nat) : Option Word := bif t.blt 4294967296 then some (.ofNat 32 t) else none

/-- The mix of `v >>> n`. -/
def right (t n : Nat) : Nat := (t >>> n) &&& every (places t) (2 ^ (32 - n) - 1)

/-- The mix of `0 - v`, if `v` is zero or one in every run. -/
def negated (t : Nat) : Option Nat := bif (masked t 4294967294).beq 0 then some (t * 4294967295) else none

/-- The mix of a result, if there is one. `x` and `y` are those of the two numbers, and `a` and `b` say what these are,
where they are the same in every run. -/
def result (op : Op) (x y : Option Nat) (a b : Option Word) : Option Nat :=
  match op with
  | .xor => x.bind fun x => y.map fun y => x ^^^ y
  | .and =>
    match b with
    | some b => x.map (masked · b.toNat)
    | none => a.bind fun a => y.map (masked · a.toNat)
  | .sll => b.bind fun b => x.map fun x => ready (b.toNat % 32) fun n => masked x (2 ^ (32 - n) - 1) <<< n
  | .srl => b.bind fun b => x.map fun x => right x (b.toNat % 32)
  | .sra => b.bind fun b => x.map fun x => ready (b.toNat % 32) fun n =>
      right x n ^^^ spread x 31 (4294967296 - 2 ^ (32 - n))
  | .sub => a.bind fun a => bif a.toNat.beq 0 then y.bind negated else none
  | .add => b.bind fun b => bif b.toNat.beq 4294967295 then (x.bind negated).map (· ^^^ 4294967295) else none
  | _ => none

/-! ## What a mix comes to -/

/-- The exclusive or of `f 0` to `f (n - 1)`. -/
def parity (f : Nat → Bool) : (n : Nat) → Bool
  | 0 => false
  | n + 1 => (parity f n).xor (f n)

theorem parity_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = g i) : parity f n = parity g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity, parity, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem parity_xor (f g : Nat → Bool) (n : Nat) :
    parity (fun i => (f i).xor (g i)) n = (parity f n).xor (parity g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, parity, parity, ih]
    cases parity f n <;> cases parity g n <;> cases f n <;> cases g n <;> rfl

theorem parity_and (f : Nat → Bool) (c : Bool) (n : Nat) : parity (fun i => f i && c) n = (parity f n && c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, parity, ih]
    cases parity f n <;> cases f n <;> cases c <;> rfl

theorem parity_false (n : Nat) : parity (fun _ => false) n = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity, ih]; rfl

theorem parity_one {f : Nat → Bool} {n k : Nat} (hk : k < n) (h : ∀ i, i ≠ k → f i = false) : parity f n = f k := by
  induction n with
  | zero => cases hk
  | succ n ih =>
    rw [parity]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with less | rfl
    · rw [ih less, h n (Nat.ne_of_gt less), Bool.xor_false]
    · rw [parity_congr (g := fun _ => false) fun i hi => h i (Nat.ne_of_lt hi), parity_false, Bool.false_xor]

/-- The bit that a place is for. The lowest place always counts. -/
def counts (rows : Nat → Word) : (place : Nat) → Bool
  | 0 => true
  | i + 1 => (rows (i / 32)).getLsbD (i % 32)

/-- Bit `b` of the number with this mix. -/
def bit (rows : Nat → Word) (t b : Nat) : Bool :=
  parity (fun i => counts rows i && t.testBit (32 * i + b)) (1 + 32 * limit)

/-- The mix `t` is that of `v`. -/
def Of (rows : Nat → Word) (t : Nat) (v : Word) : Prop := ∀ b < 32, v.getLsbD b = bit rows t b

variable {rows : Nat → Word}

theorem Of.unique {t : Nat} {v w : Word} (hv : Of rows t v) (hw : Of rows t w) : v = w :=
  BitVec.eq_of_getLsbD_eq fun b hb => (hv b hb).trans (hw b hb).symm

/-! ### Bits in their places -/

theorem split_place {b : Nat} (hb : b < 32) (c r i : Nat) (hc : c < 4294967296) :
    (c + 4294967296 * r).testBit (32 * i + b) = match i with
      | 0 => c.testBit b
      | i + 1 => r.testBit (32 * i + b) := by
  rw [Nat.add_comm c, show 4294967296 = 2 ^ 32 from rfl, Nat.testBit_two_pow_mul_add r hc]
  cases i with
  | zero => rw [ite_eq_left (by omega)]; simp
  | succ i => rw [ite_eq_right (by omega)]; congr 1; omega

theorem every_succ (n c : Nat) : every (n + 1) c = c + 4294967296 * every n c := by
  have ones : ∀ n, ∃ m, 4294967296 ^ n = 1 + 4294967295 * m := fun n => by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨1 + 4294967296 * m, by rw [Nat.pow_succ, hm]; omega⟩
  obtain ⟨m, hm⟩ := ones n
  have hn : 4294967296 ^ (n + 1) = 1 + 4294967295 * (1 + 4294967296 * m) := by
    rw [Nat.pow_succ, hm]; omega
  rw [every, every, hm, hn, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc]

theorem every_testBit {b c : Nat} (hb : b < 32) (hc : c < 4294967296) (n i : Nat) :
    (every n c).testBit (32 * i + b) = (decide (i < n) && c.testBit b) := by
  induction n generalizing i with
  | zero => simp [every]
  | succ n ih =>
    rw [every_succ, split_place hb _ _ _ hc]
    cases i with
    | zero => simp
    | succ i => simp only [ih, Nat.add_lt_add_iff_right]

/-- Behind its places, a mix has no bits. -/
theorem beyond {t i : Nat} (h : ¬ i < places t) (b : Nat) : t.testBit (32 * i + b) = false := by
  refine Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lt_places t) ?_)
  rw [show 4294967296 = 2 ^ 32 from rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem masked_testBit {t c b : Nat} (hb : b < 32) (hc : c < 4294967296) (i : Nat) :
    (masked t c).testBit (32 * i + b) = (t.testBit (32 * i + b) && c.testBit b) := by
  rw [masked, Nat.testBit_and, every_testBit hb hc]
  by_cases h : i < places t
  · simp [h]
  · simp [h, beyond h]

theorem small (n : Nat) : 2 ^ (32 - n) - 1 < 4294967296 :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le 32 n))

theorem right_testBit {t n b : Nat} (hb : b < 32) (i : Nat) :
    (right t n).testBit (32 * i + b) = (t.testBit (32 * i + (b + n)) && decide (b + n < 32)) := by
  rw [right, Nat.testBit_and, every_testBit hb (small n), Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show n + (32 * i + b) = 32 * i + (b + n) by omega]
  by_cases h : i < places t
  · simp only [h, decide_true, Bool.true_and]
    congr 2
    exact propext ⟨fun _ => by omega, fun _ => by omega⟩
  · simp [h, beyond h]

/-- A number with nothing but the lowest bit in each place, times a number that fits in a place -/
theorem mul_testBit {u c b : Nat} (hb : b < 32) (hc : c < 4294967296)
    (low : ∀ i b, 0 < b → b < 32 → u.testBit (32 * i + b) = false) (i : Nat) :
    (u * c).testBit (32 * i + b) = (u.testBit (32 * i) && c.testBit b) := by
  have first : u % 4294967296 = (u.testBit 0).toNat := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [show 4294967296 = 2 ^ 32 from rfl, Nat.testBit_mod_two_pow]
    cases k with
    | zero => cases h : u.testBit 0 <;> simp
    | succ k =>
      by_cases hk : k + 1 < 32
      · have := low 0 (k + 1) (Nat.succ_pos k) hk
        rw [Nat.mul_zero, Nat.zero_add] at this
        rw [this]
        cases u.testBit 0 <;> simp [Nat.testBit_succ]
      · cases u.testBit 0 <;> simp [Nat.testBit_succ, hk]
  have whole : u * c = u % 4294967296 * c + 4294967296 * (u / 4294967296 * c) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  have fits : u % 4294967296 * c < 4294967296 := by
    rw [first]
    cases u.testBit 0 <;> simp [hc]
  rw [whole, split_place hb _ _ _ fits]
  cases i with
  | zero =>
    rw [first]
    cases h : u.testBit 0 <;> simp
  | succ i =>
    have next (i b : Nat) : (u / 4294967296).testBit (32 * i + b) = u.testBit (32 * (i + 1) + b) := by
      rw [show 4294967296 = 2 ^ 32 from rfl, Nat.testBit_div_two_pow]
      congr 1
      omega
    exact (mul_testBit hb hc (fun i b h0 hb => (next i b).trans (low (i + 1) b h0 hb)) i).trans
      (congrArg (· && _) (next i 0))

theorem spread_testBit {t b c k : Nat} (hk : k < 32) (hc : c < 4294967296) (i : Nat) :
    (spread t b c).testBit (32 * i + k) = (t.testBit (32 * i + b) && c.testBit k) := by
  have ones (i j : Nat) (hj : j < 32) : ((t >>> b) &&& every (places t) 1).testBit (32 * i + j) =
      (t.testBit (32 * i + b + j) && (decide (i < places t) && Nat.testBit 1 j)) := by
    rw [Nat.testBit_and, every_testBit hj (by decide), Nat.testBit_shiftRight]
    congr 2
    omega
  rw [spread, mul_testBit hk hc fun i j h0 hj => by
    rw [ones i j hj]
    cases j with
    | zero => cases h0
    | succ j => simp [Nat.testBit_succ]]
  have := ones i 0 (by decide)
  simp only [Nat.add_zero] at this
  rw [this]
  by_cases h : i < places t
  · simp [h]
  · simp [beyond h]

/-! ### The results -/

theorem Of.xor {s t : Nat} {v w : Word} (hv : Of rows s v) (hw : Of rows t w) : Of rows (s ^^^ t) (v ^^^ w) :=
  fun b hb => by
    rw [BitVec.getLsbD_xor, hv b hb, hw b hb, bit, bit, bit, ← parity_xor]
    exact parity_congr fun i _ => by
      rw [Nat.testBit_xor]
      cases counts rows i <;> simp

/-- A result whose bits are bits of `v` in other places, or zero -/
theorem Of.moved {t u : Nat} {v w : Word} (hv : Of rows t v) (from' : Nat → Nat) (keep : Nat → Bool)
    (inside : ∀ b, keep b = true → b < 32 → from' b < 32)
    (hu : ∀ b < 32, ∀ i, u.testBit (32 * i + b) = (t.testBit (32 * i + from' b) && keep b))
    (hw : ∀ b < 32, w.getLsbD b = (v.getLsbD (from' b) && keep b)) : Of rows u w := fun b hb => by
  rw [hw b hb, bit, parity_congr (g := fun i => (counts rows i && t.testBit (32 * i + from' b)) && keep b)
    fun i _ => by rw [hu b hb i, Bool.and_assoc], parity_and]
  cases h : keep b with
  | false => rw [Bool.and_false, Bool.and_false]
  | true => rw [Bool.and_true, Bool.and_true, hv _ (inside b h hb)]; rfl

theorem Of.masked {t : Nat} {v : Word} (hv : Of rows t v) (c : Word) : Of rows (masked t c.toNat) (v &&& c) :=
  hv.moved id c.getLsbD (fun _ _ hb => hb) (fun _ hb i => masked_testBit hb c.isLt i) fun _ _ => BitVec.getLsbD_and

theorem Of.right {t n : Nat} {v : Word} (hv : Of rows t v) : Of rows (right t n) (v >>> n) :=
  hv.moved (· + n) (fun b => decide (b + n < 32)) (fun _ h _ => of_decide_eq_true h) (fun b hb i => right_testBit hb i)
    fun b _ => by
      rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]
      by_cases h : b + n < 32
      · simp [h]
      · simp [h, BitVec.getLsbD_of_ge _ _ (Nat.not_lt.1 h)]

theorem Of.left {t n : Nat} {v : Word} (hv : Of rows t v) (hn : n < 32) :
    Of rows (Mix.masked t (2 ^ (32 - n) - 1) <<< n) (v <<< n) := by
  refine hv.moved (· - n) (fun b => decide (n ≤ b)) (fun b _ hb => by omega) (fun b _ i => ?_) fun b hb => ?_
  · rw [Nat.testBit_shiftLeft]
    by_cases h : n ≤ b
    · rw [show 32 * i + b - n = 32 * i + (b - n) by omega, masked_testBit (by omega) (small n),
        Nat.testBit_two_pow_sub_one]
      simp [h, show n ≤ 32 * i + b by omega, show b - n < 32 - n by omega]
    · cases i with
      | zero => simp [h]
      | succ i =>
        rw [show 32 * (i + 1) + b - n = 32 * i + (32 + b - n) by omega, masked_testBit (by omega) (small n),
          Nat.testBit_two_pow_sub_one]
        simp [h, show ¬ 32 + b - n < 32 - n by omega]
  · rw [BitVec.getLsbD_shiftLeft]
    by_cases h : n ≤ b <;> simp [h, hb, Nat.not_lt.2, show b < n ↔ ¬ n ≤ b by omega]

theorem Of.spread {t b : Nat} {v : Word} (hv : Of rows t v) (hb : b < 32) (c : Word) :
    Of rows (spread t b c.toNat) (if v.getLsbD b then c else 0#32) :=
  hv.moved (fun _ => b) c.getLsbD (fun _ _ _ => hb) (fun _ hk i => spread_testBit hk c.isLt i) fun k _ => by
    cases v.getLsbD b <;> simp <;> rfl

theorem of_number (v : Word) : Of rows v.toNat v := fun b hb => by
  rw [bit, parity_one (k := 0) (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right ..))]
  · rw [Nat.mul_zero, Nat.zero_add]; rfl
  · intro i hi
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]

theorem number_holds {t : Nat} {v w : Word} (h : number t = some w) (hv : Of rows t v) : v = w := by
  unfold number at h
  cases small : t.blt 4294967296 <;> rw [small] at h <;> cases h
  refine hv.unique ?_
  have := of_number (rows := rows) (.ofNat 32 t)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using small)] at this

theorem diagonal_testBit : ∀ i < 32, ∀ b < 32, diagonal.testBit (32 * i + b) = decide (i = b) := by decide +kernel

theorem diagonal_small : diagonal.log2 = 1023 := by decide +kernel

theorem of_single {x : Nat} (hx : x < limit) : Of rows (single x) (rows x) := fun b hb => by
  have bits (i : Nat) : (single x).testBit (32 * i + b) = decide (i = 1 + 32 * x + b) := by
    rw [single, Nat.testBit_shiftLeft]
    by_cases h : 1 + 32 * x ≤ i
    · rw [show 32 * i + b - (32 + 1024 * x) = 32 * (i - (1 + 32 * x)) + b by omega]
      by_cases h' : i - (1 + 32 * x) < 32
      · rw [diagonal_testBit _ h' b hb, decide_eq_true (by omega), Bool.true_and]
        exact decide_eq_decide.2 (by omega)
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide)
          (diagonal_small ▸ by omega))), Bool.and_false]
        exact (decide_eq_false (by omega)).symm
    · rw [decide_eq_false (by omega), Bool.false_and]
      exact (decide_eq_false (by omega)).symm
  rw [bit, parity_one (k := 1 + 32 * x + b) (by omega) fun i hi => by rw [bits, decide_eq_false hi, Bool.and_false],
    bits, decide_eq_true rfl, Bool.and_true, show 1 + 32 * x + b = 32 * x + b + 1 by omega, counts]
  congr 2 <;> omega

theorem alone_holds {t x : Nat} {v : Word} (h : alone t = some x) (hv : Of rows t v) : rows x = v := by
  unfold alone at h
  rw [ready_eq] at h
  generalize lastRow t = y at h
  cases ok : y.blt limit && t.beq (single y) <;> rw [ok] at h <;> cases h
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  exact (of_single ok.1).unique (Nat.eq_of_beq_eq_true ok.2 ▸ hv)

theorem of_byte {x : Nat} (hx : x < limit) (small : rows x &&& 255#32 = rows x) : Of rows (lowByte x) (rows x) :=
  small ▸ (of_single hx).masked 255#32

theorem Of.negated {t u : Nat} {v : Word} (h : negated t = some u) (hv : Of rows t v) : Of rows u (0#32 - v) := by
  unfold Mix.negated at h
  cases low : (Mix.masked t 4294967294).beq 0 <;> rw [low] at h <;> cases h
  have low := Nat.eq_of_beq_eq_true low
  have none (i b : Nat) (h0 : 0 < b) (hb : b < 32) : t.testBit (32 * i + b) = false := by
    have := masked_testBit (t := t) (c := 4294967294) hb (by decide) i
    rw [low, Nat.zero_testBit, show 4294967294 = 2 ^ 32 - 1 - 1 from rfl] at this
    have one : Nat.testBit 4294967294 b = true := by
      have : ∀ b < 32, 0 < b → Nat.testBit 4294967294 b = true := by decide
      exact this b hb h0
    rw [show 2 ^ 32 - 1 - 1 = 4294967294 from rfl, one, Bool.and_true] at this
    exact this.symm
  have one : 0#32 - v = if v.getLsbD 0 then 4294967295#32 else 0#32 := by
    have : v = if v.getLsbD 0 then 1#32 else 0#32 := by
      refine BitVec.eq_of_getLsbD_eq fun b hb => ?_
      cases b with
      | zero => cases v.getLsbD 0 <;> rfl
      | succ b =>
        have : v.getLsbD (b + 1) = false := by
          rw [hv _ hb, bit, parity_congr (g := fun _ => false) fun i _ => by
            rw [none i _ (Nat.succ_pos b) hb, Bool.and_false], parity_false]
        rw [this]
        cases v.getLsbD 0 <;> simp [BitVec.getLsbD_one]
    cases h : v.getLsbD 0 <;> rw [h] at this <;> rw [this] <;> rfl
  rw [one]
  exact hv.moved (fun _ => 0) (BitVec.getLsbD 4294967295#32) (fun _ _ _ => by decide)
    (fun b hb i => mul_testBit hb (by decide) none i) fun b _ => by cases v.getLsbD 0 <;> simp <;> rfl

/-- A shift looks at the lowest five bits of the second number. -/
theorem amount (n : Nat) : n &&& 31 = n % 32 := Nat.and_two_pow_sub_one_eq_mod n 5

theorem ones_testBit : ∀ n < 32, 4294967296 - 2 ^ (32 - n) < 4294967296 ∧
    ∀ b < 32, (4294967296 - 2 ^ (32 - n)).testBit b = decide (32 ≤ b + n) := by decide +kernel

theorem Of.arithmetic {t n : Nat} {v : Word} (hv : Of rows t v) (hn : n < 32) :
    Of rows (Mix.right t n ^^^ Mix.spread t 31 (4294967296 - 2 ^ (32 - n))) (v.sshiftRight n) := by
  have ⟨less, ones⟩ := ones_testBit n hn
  have := hv.right (n := n) |>.xor (hv.spread (b := 31) (by decide) (.ofNat 32 (4294967296 - 2 ^ (32 - n))))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt less] at this
  rwa [show v.sshiftRight n = v >>> n ^^^ if v.getLsbD 31 then .ofNat 32 (4294967296 - 2 ^ (32 - n)) else 0#32 from ?_]
  refine BitVec.eq_of_getLsbD_eq fun b hb => ?_
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  have bit : (if v.getLsbD 31 then BitVec.ofNat 32 (4294967296 - 2 ^ (32 - n)) else 0#32).getLsbD b =
      (v.getLsbD 31 && decide (32 ≤ b + n)) := by
    cases v.getLsbD 31
    · simp
    · rw [ite_eq_left rfl, BitVec.getLsbD_ofNat, ones b hb, decide_eq_true hb]
  rw [bit]
  by_cases h : n + b < 32
  · simp [h, hb, show ¬ 32 ≤ b + n by omega]
  · simp [h, hb, show 32 ≤ b + n by omega, BitVec.getLsbD_of_ge _ _ (Nat.not_lt.1 h)]

theorem result_holds {op : Op} {x y : Option Nat} {a b : Option Word} {v w : Word} {t : Nat}
    (h : result op x y a b = some t) (hx : ∀ t, x = some t → Of rows t v) (hy : ∀ t, y = some t → Of rows t w)
    (ha : ∀ n, a = some n → v = n) (hb : ∀ n, b = some n → w = n) : Of rows t (op.eval v w) := by
  unfold result at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    exact (hx s hs).xor (hy t ht)
  · split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, hs, rfl⟩ := h
      rw [hb _ rfl]
      exact (hx s hs).masked _
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨n, hn, s, hs, rfl⟩ := h
      rw [ha n hn, Op.eval, BitVec.and_comm]
      exact (hy s hs).masked _
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, ready_eq] at h
    obtain ⟨n, hn, s, hs, rfl⟩ := h
    rw [hb n hn]
    have := (hx s hs).left (Nat.mod_lt n.toNat (y := 32) (by decide))
    simpa [Op.eval, amount] using this
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨n, hn, s, hs, rfl⟩ := h
    rw [hb n hn]
    have := (hx s hs).right (n := n.toNat % 32)
    simpa [Op.eval, amount] using this
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, ready_eq] at h
    obtain ⟨n, hn, s, hs, rfl⟩ := h
    rw [hb n hn]
    have := (hx s hs).arithmetic (Nat.mod_lt n.toNat (y := 32) (by decide))
    simpa [Op.eval, BitVec.sshiftRight', amount] using this
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    cases zero : n.toNat.beq 0 <;> rw [zero] at h
    · cases h
    · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ha n hn, show n = 0#32 from BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true zero)]
      exact (hy s hs).negated h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    cases ones : n.toNat.beq 4294967295 <;> rw [ones] at h
    · cases h
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 hu
      rw [hb n hn, show n = 4294967295#32 from BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true ones)]
      have := ((hx s hs).negated h).xor (of_number 4294967295#32)
      rwa [show Op.eval .add v 4294967295#32 = (0#32 - v) ^^^ 4294967295#32 from ?_]
      rw [show 4294967295#32 = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes, BitVec.zero_sub, BitVec.not_neg]
      exact ((BitVec.sub_eq_add_neg v 1#32).trans (congrArg (v + ·) (by decide))).symm
  · cases h

end Matchmark.Prove.Sat.Mix
