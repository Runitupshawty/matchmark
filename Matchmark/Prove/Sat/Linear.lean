/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Access

/-!
# Tables that are sums without carries

In some tables of given numbers, each bit of the number of the entry changes the entry by the same exclusive or,
whatever the other bits are. The table of a CRC is one. An entry is then the first one, with one number xored in for
each bit that is one. That takes four instructions for each bit instead of a choice for each entry, and the mixes of
rows (`Mix`) say what it comes to.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The numbers of the first list are those at the start of the second one, each with `d` xored in. -/
def differs (d : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x.beq (y ^^^ d) && differs d xs ys

/--
The first of these `2 ^ depth` numbers, or fewer, and what each bit of the place in the list changes: pairs of a bit
and a number. It is `none` if they are not of this kind.
-/
def basis : (depth : Nat) → List Nat → Option (Nat × List (Nat × Nat))
  | _, [] => none
  | 0, first :: _ => some (first, [])
  | depth + 1, first :: rest =>
    match (first :: rest).drop (2 ^ depth) with
    | [] => basis depth (first :: rest)
    | next :: high => ready (next ^^^ first) fun d =>
      let low := (first :: rest).take (2 ^ depth)
      bif differs d (next :: high) low then (basis depth low).map fun (first, more) => (first, (depth, d) :: more)
      else none

/-- What `basis` says about the number at the place with these bits. -/
def valueAt (bits : Nat → Bool) (first : Nat) : List (Nat × Nat) → Nat
  | [] => first
  | (k, d) :: more => valueAt bits first more ^^^ bif bits k then d else 0

/-- The place with these bits. -/
def placeAt (bits : Nat → Bool) : (depth : Nat) → Nat
  | 0 => 0
  | depth + 1 => (bif bits depth then 2 ^ depth else 0) + placeAt bits depth

theorem placeAt_less (bits : Nat → Bool) (depth : Nat) : placeAt bits depth < 2 ^ depth := by
  induction depth with
  | zero => exact Nat.zero_lt_one
  | succ depth ih =>
    rw [placeAt, Nat.pow_succ, Nat.mul_two]
    cases bits depth
    · exact Nat.zero_add _ ▸ Nat.lt_of_lt_of_le ih (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left ih _

theorem differs_get {d : Nat} {xs ys : List Nat} (h : differs d xs ys = true) {j x : Nat} (hx : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ x = y ^^^ d := by
  induction xs generalizing ys j with
  | nil => cases hx
  | cons x' xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have ⟨same, h⟩ := Bool.and_eq_true_iff.1 h
      cases j with
      | zero => cases hx; exact ⟨y, rfl, Nat.eq_of_beq_eq_true same⟩
      | succ j => exact ih h hx

theorem basis_holds {depth first : Nat} {all : List Nat} {more : List (Nat × Nat)}
    (h : basis depth all = some (first, more)) (bits : Nat → Bool) {x : Nat}
    (hx : all[placeAt bits depth]? = some x) : x = valueAt bits first more := by
  induction depth generalizing all more x with
  | zero =>
    cases all with
    | nil => cases h
    | cons => cases h; cases hx; rfl
  | succ depth ih =>
    cases all with
    | nil => cases h
    | cons start rest =>
      unfold basis at h
      split at h
      · rename_i none
        have short := List.drop_eq_nil_iff.1 none
        have less := (List.getElem?_eq_some_iff.1 hx).1
        rw [placeAt] at less hx
        cases one : bits depth with
        | true =>
          rw [one, Bool.cond_true] at less
          exact absurd (Nat.lt_of_lt_of_le less short) (Nat.not_lt.2 (Nat.le_add_right ..))
        | false =>
          rw [one, Bool.cond_false, Nat.zero_add] at hx
          exact ih h hx
      · rename_i next high split
        rw [ready_eq] at h
        generalize next ^^^ start = d at h
        dsimp only at h
        cases ok : differs d (next :: high) ((start :: rest).take (2 ^ depth)) <;> rw [ok] at h
        · cases h
        · obtain ⟨⟨first', more'⟩, low, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          rw [placeAt] at hx
          rw [valueAt]
          cases one : bits depth with
          | true =>
            rw [one, Bool.cond_true, ← List.getElem?_drop, split] at hx
            obtain ⟨y, hy, rfl⟩ := differs_get ok hx
            rw [ih low hy, Bool.cond_true]
          | false =>
            rw [one, Bool.cond_false, Nat.zero_add] at hx
            rw [Bool.cond_false, Nat.xor_zero]
            exact ih low ((List.getElem?_take_of_lt (placeAt_less ..)).trans hx)

/-! ## The instructions -/

/--
A row with `valueAt first more`, where the bits are those of row `d` from `bit` on. The instructions need three
registers for that, and nothing else of what they do is kept.
-/
def Paths.linear (s : Paths) (row : Rows) (d bit first : Nat) : List (Nat × Nat) → Option (Nat × Paths)
  | [] => some (s.number (.ofNat 32 first))
  | (k, change) :: more => (s.linear row d bit first more).bind fun (z, s) =>
    ready z fun z =>
    (Sat.step (s.state (setRow (setRow row 30#5 z) 31#5 d)) (.imm .sll 31#5 31#5 (.ofNat 32 (31 - (bit + k))))).bind
      fun u =>
    let s := s.having u
    (Sat.step (s.state u.row) (.imm .sra 31#5 31#5 31#32)).bind fun u =>
    let s := s.having u
    (Sat.step (s.state u.row) (.imm .and 31#5 31#5 (.ofNat 32 change))).bind fun u =>
    let s := s.having u
    (Sat.step (s.state u.row) (.reg .xor 30#5 30#5 31#5)).map fun u => (u.row 30, s.having u)

variable {s : Paths} {vs : List Word} {course : Course} {r : Regs}

/-- Bit `b` of a number decides about each bit of `c`. -/
theorem all_or_nothing (v c : Word) {b : Nat} (hb : b < 32) :
    Op.eval .and (Op.eval .sra (Op.eval .sll v (.ofNat 32 (31 - b))) 31#32) c =
      bif v.getLsbD b then c else 0#32 := by
  have amount : ∀ b < 32, (BitVec.ofNat 32 (31 - b) &&& 31#32).toNat = 31 - b := by decide
  have full : (31#32 &&& 31#32).toNat = 31 := by decide
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [Op.eval, BitVec.getLsbD_and, BitVec.sshiftRight', BitVec.shiftLeft_eq', amount b hb, full]
  have top : ((v <<< (31 - b)).sshiftRight 31).getLsbD i = v.getLsbD b := by
    rw [BitVec.getLsbD_sshiftRight, decide_eq_false (Nat.not_le.2 hi)]
    have msb : (v <<< (31 - b)).msb = v.getLsbD b := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, show 32 - 1 - (31 - b) = b by omega]
      simp [show ¬ 31 < 31 - b by omega]
    have last : (v <<< (31 - b)).getLsbD 31 = v.getLsbD b := msb ▸ (BitVec.msb_eq_getLsbD_last _).symm
    by_cases h : 31 + i < 32
    · obtain rfl : i = 0 := by omega
      simpa using last
    · simp [h, msb]
  rw [top]
  cases v.getLsbD b <;> simp

theorem Paths.linear_holds {row : Rows} {d bit first depth z : Nat} {v : Word} {more : List (Nat × Nat)} {s' : Paths}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) (hd : Puts vs d v)
    (few : bit + depth ≤ 32) (inside : ∀ k ∈ more, k.1 < depth)
    (h : s.linear row d bit first more = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      Puts vs' z (.ofNat 32 (valueAt (fun k => v.getLsbD (bit + k)) first more)) := by
  induction more generalizing z s' with
  | nil =>
    have h := Option.some.inj h
    have := number_holds sound (.ofNat 32 first)
    rwa [h] at this
  | cons change more ih =>
    obtain ⟨k, change⟩ := change
    obtain ⟨⟨z0, s0⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs0, le0, sound0, same0, hz⟩ := ih (fun k hk => inside k (.tail _ hk)) h0
    simp only [Sat.ready_eq] at h
    obtain ⟨u1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u3, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u4, h4, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨sound1, fits1⟩ := having_holds sound0
      (r := write (write r 30#5 (.ofNat 32 (valueAt (fun k => v.getLsbD (bit + k)) first more))) 31#5 v)
      (fun i rows hr => setRow_fits (setRow_fits (fun i => (regs i).mono le0 rows hr) (hz rows hr))
        (hd.mono le0 rows hr) i) h1
    obtain ⟨sound2, fits2⟩ := having_holds (s := s0.having u1) sound1 (row := u1.row)
      (fun i rows hr => (fits1 rows hr).row i) h2
    obtain ⟨sound3, fits3⟩ := having_holds (s := (s0.having u1).having u2) sound2 (row := u2.row)
      (fun i rows hr => (fits2 rows hr).row i) h3
    obtain ⟨sound4, fits4⟩ := having_holds (s := ((s0.having u1).having u2).having u3) sound3 (row := u3.row)
      (fun i rows hr => (fits3 rows hr).row i) h4
    refine ⟨_, le0.trans (((List.prefix_append ..).trans (List.prefix_append ..)).trans
      ((List.prefix_append ..).trans (List.prefix_append ..))), sound4, same0, fun rows hr => ?_⟩
    refine ((fits4 rows hr).row 30#5).trans ?_
    have less : bit + k < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (inside _ (.head _)) bit) few
    have same (r : Regs) (v : Word) (i : Reg) (h : i ≠ 0#5) : read (write r i v) i = v := by
      simp only [RV32.read, RV32.write, h, ite_false, ite_true]
    have other (r : Regs) (v : Word) (i j : Reg) (h : j ≠ i) : read (write r i v) j = read r j := by
      simp only [RV32.read, RV32.write, h, ite_false]
    simp only [exec, same _ _ 31#5 (by decide), same _ _ 30#5 (by decide), other _ _ 31#5 30#5 (by decide),
      all_or_nothing _ _ less]
    rw [valueAt, BitVec.ofNat_xor, Op.eval]
    cases v.getLsbD (bit + k) <;> rfl

theorem basis_inside {depth first : Nat} {all : List Nat} {more : List (Nat × Nat)}
    (h : basis depth all = some (first, more)) : ∀ k ∈ more, k.1 < depth := by
  induction depth generalizing all more with
  | zero =>
    cases all with
    | nil => cases h
    | cons => cases h; exact nofun
  | succ depth ih =>
    cases all with
    | nil => cases h
    | cons start rest =>
      unfold basis at h
      split at h
      · exact fun k hk => Nat.lt_succ_of_lt (ih h k hk)
      · rw [ready_eq] at h
        dsimp only at h
        cases ok : differs _ _ ((start :: rest).take (2 ^ depth)) <;> rw [ok] at h
        · cases h
        · obtain ⟨⟨first', more'⟩, low, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (ih low k hk)

end Matchmark.Prove.Sat
