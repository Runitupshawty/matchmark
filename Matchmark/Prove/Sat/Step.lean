/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Operations

/-!
# One instruction on unknown inputs

`step` does an instruction that calculates: the numbers it puts in new rows get clauses, and the
register it writes is then in another row. What was calculated before is not calculated again.

`step_fits` says that this is right: with the numbers of a real run in the new rows, all clauses are
true, and the rows hold what the registers hold after the instruction.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The numbers that an instruction puts in new rows. -/
def newRows (r : Regs) : Instr → List Word
  | .reg op _ rs1 rs2 => opRows op (read r rs1) (read r rs2)
  | .imm op _ rs1 value => value :: opRows op (read r rs1) value
  | .lui _ value => [value]
  | .branch .. | .jump .. | .ret => []

/-- A previously calculated operation on immutable rows. -/
structure Result where
  op : Op
  x : Nat
  y : Nat
  z : Nat

def Result.Holds (d : Result) (rows : Nat → Word) : Prop :=
  rows d.z = d.op.eval (rows d.x) (rows d.y)

/-- Operations for which swapping the arguments preserves the answer. -/
def commutative : Op → Bool
  | .add | .xor | .and | .or => true
  | _ => false

theorem eval_swap {op : Op} (h : commutative op = true) (x y : Word) :
    op.eval x y = op.eval y x := by
  cases op <;> simp_all [commutative, Op.eval, BitVec.add_comm, BitVec.xor_comm,
    BitVec.and_comm, BitVec.or_comm]

def Result.Matches (d : Result) (op : Op) (x y : Nat) : Prop :=
  d.op = op ∧ ((d.x = x ∧ d.y = y) ∨
    (commutative op = true ∧ d.x = y ∧ d.y = x))

instance (d : Result) (op : Op) (x y : Nat) : Decidable (d.Matches op x y) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

theorem Result.match_holds {d : Result} {op : Op} {x y : Nat} {rows : Nat → Word}
    (hm : d.Matches op x y) (h : d.Holds rows) : rows d.z = op.eval (rows x) (rows y) := by
  rcases hm with ⟨rfl, (⟨rfl, rfl⟩ | ⟨hc, rfl, rfl⟩)⟩
  · exact h
  · exact h.trans (eval_swap hc _ _)

/-- A row with a known constant value. -/
structure Constant where
  value : Word
  row : Nat

def Constant.Holds (c : Constant) (rows : Nat → Word) : Prop := rows c.row = c.value

/-- Where things stand in a run on unknown inputs. -/
structure State where
  /-- the row that holds what a register holds -/
  row : Nat → Nat
  /-- the number of rows so far -/
  next : Nat
  families : List Family
  known : List Known
  results : List Result
  constants : List Constant

/-- Register `rd` is now in row `z`. Nothing is ever written to `x0`. -/
def setRow (row : Nat → Nat) (rd : Reg) (z : Nat) : Nat → Nat :=
  if rd.toNat = 0 then row else fun i => if i = rd.toNat then z else row i

def step (s : State) : Instr → Option State
  | .reg op rd rs1 rs2 =>
    let x := s.row rs1.toNat
    let y := s.row rs2.toNat
    match s.results.find? (fun d => decide (d.Matches op x y)) with
    | some d => some { s with row := setRow s.row rd d.z, next := s.next + opSize op }
    | none =>
      (opFamilies op x y s.next).map fun (fs, ks) =>
        { row := setRow s.row rd s.next
          next := s.next + opSize op
          families := fs ++ s.families
          known := ks ++ s.known
          results := ⟨op, x, y, s.next⟩ :: s.results
          constants := s.constants }
  | .imm op rd rs1 value =>
    let c := s.constants.find? (fun c => decide (c.value = value))
    let y := c.map (·.row) |>.getD s.next
    let x := s.row rs1.toNat
    match s.results.find? (fun d => decide (d.Matches op x y)) with
    | some d => some { s with row := setRow s.row rd d.z, next := s.next + (opSize op + 1) }
    | none =>
      (opFamilies op x y (s.next + 1)).map fun (fs, ks) =>
        { row := setRow s.row rd (s.next + 1)
          next := s.next + (opSize op + 1)
          families := fs ++ s.families
          known := (if c.isSome then [] else [.value s.next value]) ++ ks ++ s.known
          results := ⟨op, x, y, s.next + 1⟩ :: s.results
          constants := if c.isSome then s.constants else ⟨value, s.next⟩ :: s.constants }
  | .lui rd value =>
    match s.constants.find? (fun c => decide (c.value = value)) with
    | some c => some { s with row := setRow s.row rd c.row, next := s.next + 1 }
    | none => some { s with
      row := setRow s.row rd s.next
      next := s.next + 1
      known := .value s.next value :: s.known
      constants := ⟨value, s.next⟩ :: s.constants }
  | .branch .. | .jump .. | .ret => none

/-- What the state says is true when the rows hold these numbers and the registers hold `r`. -/
structure State.Fits (s : State) (rows : Nat → Word) (r : Regs) : Prop where
  row : ∀ i : Reg, rows (s.row i.toNat) = read r i
  families : ∀ f ∈ s.families, f.Holds rows
  known : ∀ k ∈ s.known, k.Holds rows
  results : ∀ d ∈ s.results, d.Holds rows
  constants : ∀ c ∈ s.constants, c.Holds rows

theorem setRow_fits {row : Nat → Nat} {rows : Nat → Word} {r : Regs} {rd : Reg} {z : Nat} {v : Word}
    (h : ∀ i : Reg, rows (row i.toNat) = read r i) (hz : rows z = v) (i : Reg) :
    rows (setRow row rd z i.toNat) = read (write r rd v) i := by
  unfold setRow
  by_cases h0 : rd = 0#5
  · subst h0
    have : read (write r 0#5 v) i = read r i := by
      by_cases hi : i = 0#5 <;> simp [RV32.read, RV32.write, hi]
    simpa [this] using h i
  · have : rd.toNat ≠ 0 := fun hn => h0 (BitVec.eq_of_toNat_eq (by simpa using hn))
    rw [ite_eq_right this]
    by_cases hi : i = rd
    · subst hi
      simp [hz, RV32.read, RV32.write, h0]
    · have : i.toNat ≠ rd.toNat := fun hn => hi (BitVec.eq_of_toNat_eq hn)
      simp [this, h i, RV32.read, RV32.write, hi]

theorem step_fits {s s' : State} {i : Instr} {rows : Nat → Word} {r : Regs}
    (h : step s i = some s') (fits : s.Fits rows r)
    (new : ∀ j < (newRows r i).length, rows (s.next + j) = (newRows r i).getD j 0#32) :
    s'.Fits rows (exec r i) ∧ s'.next = s.next + (newRows r i).length := by
  cases i with
  | reg op rd rs1 rs2 =>
    simp only [step] at h
    split at h
    · rename_i d hd
      have hm := List.find?_some hd
      have hp : d.Matches op (s.row rs1.toNat) (s.row rs2.toNat) := by simpa using hm
      have hz := Result.match_holds hp (fits.results d (List.mem_of_find?_eq_some hd))
      cases h
      simp only [newRows, length_opRows]
      refine ⟨⟨setRow_fits fits.row ?_, fits.families, fits.known, fits.results, fits.constants⟩, trivial⟩
      simpa [fits.row] using hz
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs, ks⟩, hf, rfl⟩ := h
      simp only [newRows, length_opRows] at new ⊢
      have ⟨h1, h2⟩ := opFamilies_hold hf (rows := rows) (by rw [fits.row, fits.row]; exact new)
      refine ⟨⟨setRow_fits fits.row (new 0 (by cases op <;> decide)), ?_, ?_, ?_, fits.constants⟩, trivial⟩
      · exact fun f hf => (List.mem_append.1 hf).elim (h1 f) (fits.families f)
      · exact fun k hk => (List.mem_append.1 hk).elim (h2 k) (fits.known k)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · simpa [Result.Holds, fits.row, opRows] using new 0 (by cases op <;> decide)
        · exact fits.results d hd
  | imm op rd rs1 value =>
    simp only [step] at h
    generalize hc : s.constants.find? (fun c => decide (c.value = value)) = c at h
    have hv : rows ((c.map (·.row)).getD s.next) = value := by
      cases c with
      | none => simpa [newRows] using new 0 (by simp [newRows])
      | some c =>
        have hm := List.find?_some hc
        have he : c.value = value := by simpa using hm
        simpa [Constant.Holds, he] using fits.constants c (List.mem_of_find?_eq_some hc)
    split at h
    · rename_i d hd
      have hm := List.find?_some hd
      have hp : d.Matches op (s.row rs1.toNat) ((c.map (·.row)).getD s.next) := by simpa using hm
      have hz := Result.match_holds hp (fits.results d (List.mem_of_find?_eq_some hd))
      cases h
      simp only [newRows, List.length_cons, length_opRows]
      refine ⟨⟨setRow_fits fits.row ?_, fits.families, fits.known, fits.results, fits.constants⟩, trivial⟩
      simpa [fits.row, hv] using hz
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs, ks⟩, hf, rfl⟩ := h
      simp only [newRows, List.length_cons, length_opRows] at new ⊢
      have new' : ∀ j < opSize op, rows (s.next + 1 + j) = (opRows op (read r rs1) value).getD j 0#32 := by
        intro j hj
        have := new (j + 1) (by omega)
        rw [Nat.add_assoc, Nat.add_comm 1 j]
        exact this
      have ⟨h1, h2⟩ := opFamilies_hold hf (rows := rows) (by rw [fits.row, hv]; exact new')
      refine ⟨⟨setRow_fits fits.row (new' 0 (by cases op <;> decide)), ?_, ?_, ?_, ?_⟩, trivial⟩
      · exact fun f hf => (List.mem_append.1 hf).elim (h1 f) (fits.families f)
      · intro k hk
        cases c with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at hk
          rcases hk with rfl | hk | hk
          · exact Known.value_holds hv
          · exact h2 k hk
          · exact fits.known k hk
        | some c =>
          simp only [Option.isSome_some, ite_true, List.nil_append, List.mem_append] at hk
          exact hk.elim (h2 k) (fits.known k)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · simpa [Result.Holds, fits.row, hv, opRows] using new' 0 (by cases op <;> decide)
        · exact fits.results d hd
      · intro d hd
        cases c with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact hv
          · exact fits.constants d hd
        | some c =>
          simp only [Option.isSome_some, ite_true] at hd
          exact fits.constants d hd
  | lui rd value =>
    simp only [step] at h
    split at h
    · rename_i c hc
      have hm := List.find?_some hc
      have he : c.value = value := by simpa using hm
      have hv := fits.constants c (List.mem_of_find?_eq_some hc)
      cases h
      simp only [newRows, List.length_cons, List.length_nil]
      exact ⟨⟨setRow_fits fits.row (by simpa [Constant.Holds, he] using hv), fits.families, fits.known, fits.results, fits.constants⟩, trivial⟩
    · cases h
      have hv : rows s.next = value := new 0 (by simp [newRows])
      refine ⟨⟨setRow_fits fits.row hv, fits.families, ?_, fits.results, ?_⟩, rfl⟩
      · intro k hk
        cases hk with
        | head => exact Known.value_holds hv
        | tail _ hk => exact fits.known k hk
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hv
        · exact fits.constants c hc
  | branch _ _ _ _ => cases h
  | jump _ => cases h
  | ret => cases h

end Matchmark.Prove.Sat
