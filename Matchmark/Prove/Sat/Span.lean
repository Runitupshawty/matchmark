/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Total
import Matchmark.Prove.Sat.Rows

/-!
# How large a number can be

Code that divides by a constant takes an estimate of the quotient, made of shifts and sums, and corrects it. That is
right only because what is left over is small, and a SAT solver does not find out how small it is.

A shift to the right by `k` loses less than `2 ^ k`. So a number `v` made from the number `x` in one row with shifts and
sums is a multiple of `x`, up to an error with known limits. A `Span` says which multiple, and what the limits are. If
`v` is a sum of such numbers, their spans add up, and the errors that cancel out are gone from the limits.

A total counts modulo `2 ^ 32`. `ofTotal` takes the rows with a count in the upper half as those that are subtracted. If
the span says that the result is then neither negative nor too large for 32 bits, nothing was lost.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/--
Limits for a number `v` that come from the number `x` in row `base`, which is at most `most`:
`times * x + low ≤ parts * v + less ≤ times * x + low + width`.
-/
structure Span where
  base : Nat
  most : Nat
  parts : Nat
  times : Nat
  low : Nat
  less : Nat
  width : Nat

namespace Span

structure Holds (rows : Nat → Word) (f : Span) (v : Nat) : Prop where
  pos : 0 < f.parts
  base : (rows f.base).toNat ≤ f.most
  least : f.times * (rows f.base).toNat + f.low ≤ f.parts * v + f.less
  most : f.parts * v + f.less ≤ f.times * (rows f.base).toNat + f.low + f.width

/-- The number in row `z`, which is at most `most`. -/
def ofRow (z most : Nat) : Span := ⟨z, most, 1, 1, 0, 0, 0⟩

/-- A number that is the same in every run. -/
def constant (c : Nat) : Span := ⟨0, 4294967295, 1, 0, c, 0, 0⟩

/-- `go` with this span, whose numbers are worked out first. -/
def ready {α : Type} (f : Span) (go : Span → α) : α :=
  Sat.ready f.times fun times => Sat.ready f.low fun low => Sat.ready f.less fun less =>
    Sat.ready f.width fun width => Sat.ready f.parts fun parts => go ⟨f.base, f.most, parts, times, low, less, width⟩

/-- The same limits for `n` times as many parts. -/
def finer (n : Nat) (f : Span) : Span :=
  { f with parts := f.parts * n, times := f.times * n, low := f.low * n, less := f.less * n, width := f.width * n }

/-- The limits for `n` times the number. -/
def scale (n : Nat) (f : Span) : Span :=
  { f with times := f.times * n, low := f.low * n, less := f.less * n, width := f.width * n }

/-- Limits that do not depend on another number. -/
def flat (f : Span) : Span := { f with times := 0, width := f.times * f.most + f.width }

/-- The two spans with equal parts, and with limits that come from the same row. The first one of them says which. -/
def meet (f g : Span) : Option (Span × Span) :=
  let f' := f.finer (g.parts / f.parts)
  let g' := g.finer (f.parts / g.parts)
  let f' := bif f.parts.ble g.parts then f' else f
  let g' := bif f.parts.ble g.parts then g else g'
  bif f'.parts.beq g'.parts then
    some <|
      bif f.times.beq 0 then ({ f' with base := g.base, most := g.most }, g')
      else bif g.times.beq 0 || f.base.beq g.base then (f', { g' with base := f.base, most := f.most })
      else (f'.flat, { g'.flat with base := f.base, most := f.most })
  else none

/-- The limits for the sum of the two numbers. -/
def plus (f g : Span) : Option Span :=
  (f.meet g).map fun (f, g) =>
    { f with
      times := f.times + g.times, low := f.low + g.low, less := f.less + g.less, width := f.width + g.width }

/-- The limits for the first number without the second one, if they say that the second one is not larger. -/
def minus (f g : Span) : Option Span :=
  bif (g.times + g.low + g.width).beq 0 then some f
  else (f.meet g).bind fun (f, g) =>
    bif g.times.ble f.times && (f.less + (g.low + g.width)).ble (f.low + g.less) then
      some { f with
        times := f.times - g.times, low := f.low + g.less, less := f.less + (g.low + g.width)
        width := f.width + g.width }
    else none

/-- The limits after a shift to the right by `k`. -/
def shift (k : Nat) (f : Span) : Span :=
  { f with
    parts := f.parts * 2 ^ k, less := f.less + f.parts * (2 ^ k - 1), width := f.width + f.parts * (2 ^ k - 1) }

/-- No number with these limits is larger. -/
def top (f : Span) : Nat := (f.times * f.most + f.low + f.width - f.less) / f.parts

/--
The limits for two numbers after `c` times the number with span `f` came to their difference: it goes to the first
number, or `2 ^ 32 - c` times to the second one if `c` is in the upper half.
-/
def put (f : Span) (c : Nat) (add sub : Span) : Option (Span × Span) :=
  bif c.blt 2147483648 then (add.plus (f.scale c)).map fun add => (add, sub)
  else (sub.plus (f.scale (4294967296 - c))).map fun sub => (add, sub)

/--
The limits for two numbers whose difference is the number with total `t`, if `add` and `sub` have the limits for two
numbers to begin with. `look` has the limits for the number in a row. There may be `rows` rows in the total.
-/
def collect (look : Nat → Span) : (rows : Nat) → (t : Nat) → (add sub : Span) → Option (Span × Span)
  | 0, _, _, _ => none
  | rows + 1, t, add, sub =>
    bif t.blt 18446744073709551616 then Sat.ready (t % 4294967296) fun c => put (constant 1) c add sub
    else
      Sat.ready (Total.placeOf 12 (t / 18446744073709551616)) fun x =>
      Sat.ready (18446744073709551616 ^ (x + 1)) fun place =>
      Sat.ready (t / place) fun c =>
      Sat.ready (t % place) fun rest =>
        bif x.blt 4095 && (c.blt 4294967296 && t.beq (Total.more rest c place)) then
          (put (look x) c add sub).bind fun both =>
            both.1.ready fun add => both.2.ready fun sub => collect look rows rest add sub
        else none

/-- The limits for the number with this total, if they show that it is the sum without anything lost. -/
def ofTotal (look : Nat → Span) (t : Nat) : Option Span :=
  (collect look 16 t (constant 0) (constant 0)).bind fun (add, sub) => (add.minus sub).bind fun f => f.ready fun f =>
    bif f.top.blt 4294967296 then some f else none

/-! ## What the limits say -/

variable {rows : Nat → Word} {f g : Span} {v w : Nat}

theorem ready_eq {α : Type} (f : Span) (go : Span → α) : f.ready go = go f := by simp only [ready, Sat.ready_eq]

theorem ofRow_holds {z most : Nat} (h : (rows z).toNat ≤ most) : (ofRow z most).Holds rows (rows z).toNat :=
  ⟨Nat.one_pos, h, by simp [ofRow], by simp [ofRow]⟩

theorem constant_holds (c : Nat) : (constant c).Holds rows c := by
  have less : (rows 0).toNat ≤ 4294967295 := by have := (rows 0).isLt; omega
  exact ⟨Nat.one_pos, less, by simp [constant], by simp [constant]⟩

theorem Holds.finer (h : f.Holds rows v) {n : Nat} (hn : 0 < n) : (f.finer n).Holds rows v := by
  have low := Nat.mul_le_mul_right n h.least
  have high := Nat.mul_le_mul_right n h.most
  refine ⟨Nat.mul_pos h.pos hn, h.base, ?_, ?_⟩ <;> simp only [Span.finer] <;>
    simp only [Nat.add_mul, Nat.mul_right_comm _ _ n] at low high ⊢ <;> assumption

theorem Holds.scale (h : f.Holds rows v) (n : Nat) : (f.scale n).Holds rows (n * v) := by
  have low := Nat.mul_le_mul_right n h.least
  have high := Nat.mul_le_mul_right n h.most
  refine ⟨h.pos, h.base, ?_, ?_⟩ <;> simp only [Span.scale] <;> rw [Nat.mul_comm n v, ← Nat.mul_assoc] <;>
    simp only [Nat.add_mul, Nat.mul_right_comm _ _ n] at low high ⊢ <;> assumption

theorem Holds.flat (h : f.Holds rows v) : f.flat.Holds rows v := by
  have := Nat.mul_le_mul_left f.times h.base
  have low := h.least
  have high := h.most
  refine ⟨h.pos, h.base, ?_, ?_⟩ <;> simp only [Span.flat] <;> omega

/-- Without a multiple of it, any other row will do. -/
theorem Holds.rebase (h : f.Holds rows v) (none' : f.times = 0) {base most : Nat} (hb : (rows base).toNat ≤ most) :
    { f with base, most }.Holds rows v := by
  have low := h.least
  have high := h.most
  rw [none'] at low high
  refine ⟨h.pos, hb, ?_, ?_⟩ <;> dsimp only <;> rw [none'] <;> omega

theorem Holds.meet {f' g' : Span} (hf : f.Holds rows v) (hg : g.Holds rows w) (h : f.meet g = some (f', g')) :
    f'.Holds rows v ∧ g'.Holds rows w ∧ f'.parts = g'.parts ∧ f'.base = g'.base := by
  unfold Span.meet at h
  dsimp only at h
  have both : ∃ f1 g1 : Span, (bif f.parts.ble g.parts then f.finer (g.parts / f.parts) else f) = f1 ∧
      (bif f.parts.ble g.parts then g else g.finer (f.parts / g.parts)) = g1 ∧
      f1.Holds rows v ∧ g1.Holds rows w ∧ f1.base = f.base ∧ g1.base = g.base ∧ (f.times = 0 → f1.times = 0) ∧
      (g.times = 0 → g1.times = 0) := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    cases le : f.parts.ble g.parts
    · have le : ¬ f.parts ≤ g.parts := fun h => by simp [Nat.ble_eq_true_of_le h] at le
      refine ⟨hf, hg.finer (Nat.div_pos (by omega) hg.pos), rfl, rfl, id, fun h => ?_⟩
      show g.times * _ = 0
      rw [h, Nat.zero_mul]
    · refine ⟨hf.finer (Nat.div_pos (Nat.le_of_ble_eq_true le) hf.pos), hg, rfl, rfl, fun h => ?_, id⟩
      show f.times * _ = 0
      rw [h, Nat.zero_mul]
  obtain ⟨f1, g1, ef, eg, hf1, hg1, bf, bg, zf, zg⟩ := both
  rw [ef, eg] at h
  cases same : f1.parts.beq g1.parts <;> rw [same] at h
  · cases h
  have same := Nat.eq_of_beq_eq_true same
  cases h1 : f.times.beq 0 <;> rw [h1] at h
  · cases h2 : g.times.beq 0 || f.base.beq g.base <;> rw [h2] at h <;> cases h
    · exact ⟨hf1.flat, hg1.flat.rebase rfl hf.base, same, bf⟩
    · refine ⟨hf1, ?_, same, bf⟩
      rcases Bool.or_eq_true_iff.1 h2 with h2 | h2
      · exact hg1.rebase (zg (Nat.eq_of_beq_eq_true h2)) hf.base
      · have eq : g1.base = f.base := bg.trans (Nat.eq_of_beq_eq_true h2).symm
        exact ⟨hg1.pos, hf.base, eq ▸ hg1.least, eq ▸ hg1.most⟩
  · cases h
    exact ⟨hf1.rebase (zf (Nat.eq_of_beq_eq_true h1)) hg.base, hg1, same, bg.symm⟩

theorem Holds.plus {s : Span} (hf : f.Holds rows v) (hg : g.Holds rows w) (h : f.plus g = some s) :
    s.Holds rows (v + w) := by
  obtain ⟨⟨f', g'⟩, met, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨hf, hg, parts, base⟩ := hf.meet hg met
  have low := hg.least
  have high := hg.most
  rw [← parts, ← base] at low high
  have := hf.least
  have := hf.most
  refine ⟨hf.pos, hf.base, ?_, ?_⟩ <;> simp only [Nat.add_mul, Nat.mul_add] <;> omega

theorem Holds.minus {s : Span} (hf : f.Holds rows v) (hg : g.Holds rows w) (h : f.minus g = some s) :
    w ≤ v ∧ s.Holds rows (v - w) := by
  unfold Span.minus at h
  cases none' : (g.times + g.low + g.width).beq 0 <;> rw [none'] at h
  · obtain ⟨⟨f', g'⟩, met, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hf, hg, parts, base⟩ := hf.meet hg met
    dsimp only at h
    cases ok : g'.times.ble f'.times && (f'.less + (g'.low + g'.width)).ble (f'.low + g'.less) <;> rw [ok] at h <;>
      cases h
    simp only [Bool.and_eq_true, Nat.ble_eq] at ok
    have low := hg.least
    have high := hg.most
    rw [← parts, ← base] at low high
    have low' := hf.least
    have high' := hf.most
    have more := Nat.mul_le_mul_right (rows f'.base).toNat ok.1
    have le : f'.parts * w ≤ f'.parts * v := by omega
    have le := Nat.le_of_mul_le_mul_left le hf.pos
    refine ⟨le, hf.pos, hf.base, ?_, ?_⟩ <;> simp only [Nat.sub_mul, Nat.mul_sub] <;> omega
  · cases h
    have none' := Nat.eq_of_beq_eq_true none'
    have high := hg.most
    rw [show g.times = 0 by omega, Nat.zero_mul] at high
    have : g.parts * w = 0 := by omega
    obtain rfl : w = 0 := (Nat.mul_eq_zero.1 this).resolve_left (Nat.pos_iff_ne_zero.1 hg.pos)
    exact ⟨Nat.zero_le _, hf⟩

theorem Holds.shift (h : f.Holds rows v) (k : Nat) : (f.shift k).Holds rows (v / 2 ^ k) := by
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have low := h.least
  have high := h.most
  have less := Nat.mul_le_mul_left f.parts (Nat.div_mul_le_self v (2 ^ k))
  have more : v ≤ v / 2 ^ k * 2 ^ k + (2 ^ k - 1) := by
    have := Nat.div_add_mod' v (2 ^ k)
    have := Nat.mod_lt v pos
    omega
  have more := Nat.mul_le_mul_left f.parts more
  rw [Nat.mul_add] at more
  have same : f.parts * 2 ^ k * (v / 2 ^ k) = f.parts * (v / 2 ^ k * 2 ^ k) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k)]
  refine ⟨Nat.mul_pos h.pos pos, h.base, ?_, ?_⟩ <;> simp only [Span.shift] <;> rw [same] <;> omega

theorem Holds.le_top (h : f.Holds rows v) : v ≤ f.top := by
  rw [top, Nat.le_div_iff_mul_le h.pos, Nat.mul_comm]
  have := Nat.mul_le_mul_left f.times h.base
  have := h.most
  omega

/-- A row that is added `c` times is subtracted `2 ^ 32 - c` times. -/
theorem ofNat_opposite {c : Nat} (h : c < 4294967296) : BitVec.ofNat 32 (4294967296 - c) = -.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 from h)]

theorem ofNat_times (v c : Nat) (w : Word) : BitVec.ofNat 32 (v + c * w.toNat) = .ofNat 32 v + .ofNat 32 c * w := by
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem add_sub_add (v w a b : Word) : v + a - w + b = v - w + (b + a) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc v, BitVec.add_comm a, BitVec.add_comm b,
    BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

theorem sub_neg_add (v w a b : Word) : v - (w + -a) + b = v - w + (b + a) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.sub_eq_add_neg,
    BitVec.add_comm b, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

theorem value_place {x : Nat} (hx : x < 4095) : Total.value rows (18446744073709551616 ^ (x + 1)) = rows x := by
  have low : BitVec.ofNat 32 (18446744073709551616 ^ (x + 1)) = 0#32 := by
    have := Total.ofNat_place 0 (18446744073709551616 ^ x)
    rwa [Nat.zero_add, Nat.mul_comm, ← Nat.pow_succ] at this
  rw [Total.value_eq, low, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Total.sumOf_place rows hx, BitVec.zero_add]

theorem value_more_place {x c t rest : Nat} (hx : x < 4095) (hc : c < 4294967296)
    (h : t = Total.more rest c (18446744073709551616 ^ (x + 1))) :
    Total.value rows t = Total.value rows rest + .ofNat 32 c * rows x := by
  have place := value_place (rows := rows) hx
  generalize 18446744073709551616 ^ (x + 1) = p at h place
  rw [h, Total.value_more _ hc, place]

theorem put_holds {f add sub : Span} {both : Span × Span} {c : Nat} {u : Word} (hf : f.Holds rows u.toNat)
    (hc : c < 4294967296) (ha : add.Holds rows v) (hs : sub.Holds rows w) (h : put f c add sub = some both) :
    ∃ v' w', both.1.Holds rows v' ∧ both.2.Holds rows w' ∧
      BitVec.ofNat 32 v' - .ofNat 32 w' = .ofNat 32 v - .ofNat 32 w + .ofNat 32 c * u := by
  have opposite := ofNat_opposite hc
  unfold put at h
  generalize 4294967296 - c = o at h opposite
  generalize c.blt 2147483648 = b at h
  cases b
  · obtain ⟨sub', hs', h⟩ := Option.map_eq_some_iff.1 (show (sub.plus (f.scale o)).map _ = _ from h)
    subst h
    refine ⟨v, _, ha, hs.plus (hf.scale o) hs', ?_⟩
    rw [ofNat_times, opposite, BitVec.neg_mul]
    have := sub_neg_add (.ofNat 32 v) (.ofNat 32 w) (.ofNat 32 c * u) 0#32
    rwa [BitVec.add_zero, BitVec.zero_add] at this
  · obtain ⟨add', ha', h⟩ := Option.map_eq_some_iff.1 (show (add.plus (f.scale c)).map _ = _ from h)
    subst h
    refine ⟨_, w, ha.plus (hf.scale c) ha', hs, ?_⟩
    rw [ofNat_times]
    have := add_sub_add (.ofNat 32 v) (.ofNat 32 w) (.ofNat 32 c * u) 0#32
    rwa [BitVec.add_zero, BitVec.zero_add] at this

theorem collect_holds {look : Nat → Span} (hl : ∀ x, (look x).Holds rows (rows x).toNat) {n t : Nat}
    {add sub : Span} {both : Span × Span} (ha : add.Holds rows v) (hs : sub.Holds rows w)
    (h : collect look n t add sub = some both) :
    ∃ v' w', both.1.Holds rows v' ∧ both.2.Holds rows w' ∧
      BitVec.ofNat 32 v' - .ofNat 32 w' = .ofNat 32 v - .ofNat 32 w + Total.value rows t := by
  induction n generalizing t add sub v w with
  | zero => cases h
  | succ n ih =>
    unfold collect at h
    simp only [Sat.ready_eq, Span.ready_eq] at h
    cases last : t.blt 18446744073709551616 <;> rw [last] at h
    · replace h := (Bool.cond_false ..).symm.trans h
      generalize Total.placeOf 12 (t / 18446744073709551616) = x at h
      generalize t / 18446744073709551616 ^ (x + 1) = c at h
      generalize t % 18446744073709551616 ^ (x + 1) = rest at h
      cases ok : x.blt 4095 && (c.blt 4294967296 && t.beq (Total.more rest c (18446744073709551616 ^ (x + 1)))) <;>
        rw [ok] at h
      · cases h
      replace h := (Bool.cond_true ..).symm.trans h
      simp only [Bool.and_eq_true, Nat.blt_eq] at ok
      obtain ⟨hx, hc, ht⟩ := ok
      have ht := value_more_place hx hc (Nat.eq_of_beq_eq_true ht) (rows := rows)
      obtain ⟨both', first, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v', w', ha, hs, sum⟩ := put_holds (hl x) hc ha hs first
      obtain ⟨v', w', ha, hs, sum'⟩ := ih ha hs h
      refine ⟨v', w', ha, hs, sum'.trans ?_⟩
      rw [sum, ht, BitVec.add_assoc, BitVec.add_comm (Total.value rows rest)]
    · replace h := (Bool.cond_true ..).symm.trans h
      have small : Total.value rows t = .ofNat 32 (t % 4294967296) := by
        rw [Total.ofNat_mod]
        exact Total.number_holds (by rw [Total.number, last]; rfl)
      have less : t % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
      generalize t % 4294967296 = c at h less small
      obtain ⟨v', w', ha, hs, sum⟩ := put_holds (u := 1#32) (constant_holds 1) less ha hs h
      refine ⟨v', w', ha, hs, ?_⟩
      rw [sum, small, BitVec.mul_one]

theorem ofTotal_holds {look : Nat → Span} (hl : ∀ x, (look x).Holds rows (rows x).toNat) {t : Nat}
    (h : ofTotal look t = some f) : f.Holds rows (Total.value rows t).toNat := by
  obtain ⟨⟨add, sub⟩, both, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Span.ready_eq] at h
  cases less : f'.top.blt 4294967296 <;> rw [less] at h <;> cases h
  obtain ⟨v, w, ha, hs, sum⟩ := collect_holds hl (constant_holds 0) (constant_holds 0) both
  obtain ⟨le, holds⟩ := ha.minus hs hf
  have less : v - w < 4294967296 := Nat.lt_of_le_of_lt holds.le_top (by simpa using less)
  have same : Total.value rows t = .ofNat 32 (v - w) := by
    rw [BitVec.sub_self, BitVec.zero_add] at sum
    rw [← sum]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt less]
  exact holds

end Span

end Matchmark.Prove.Sat
