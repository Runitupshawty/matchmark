/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Run
import Matchmark.Prove.Sat.Operations

/-!
# From a computed answer to a proof about a claim

`problem` runs both pieces of code on unknown inputs. It gives every number a row and collects the
clauses about their bits. One more clause says that some compared register ends up different. If
resolution shows that these clauses contradict each other, the two pieces of code do the same.

`equivalent_of_check` is the theorem behind this. A proof about a claim is then nothing but this
theorem and the list of resolution steps, and Lean's kernel computes that the steps are right.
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

/-- The numbers that code puts in new rows. -/
def codeRows : List Instr → Regs → List Word
  | [], _ => []
  | i :: rest, r => newRows r i ++ codeRows rest (exec r i)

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

def steps (s : State) : List Instr → Option State
  | [] => some s
  | i :: rest =>
    match step s i with
    | none => none
    | some s => steps s rest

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

theorem steps_fits {code : List Instr} {s s' : State} {rows : Nat → Word} {r : Regs}
    (h : steps s code = some s') (fits : s.Fits rows r)
    (new : ∀ j < (codeRows code r).length, rows (s.next + j) = (codeRows code r).getD j 0#32) :
    s'.Fits rows (after code r) ∧ s'.next = s.next + (codeRows code r).length := by
  induction code generalizing s r with
  | nil =>
    cases h
    exact ⟨fits, rfl⟩
  | cons i rest ih =>
    unfold steps at h
    split at h
    · cases h
    · rename_i s1 h1
      simp only [codeRows, List.length_append] at new ⊢
      have ⟨f1, n1⟩ := step_fits h1 fits fun j hj => by
        rw [new j (by omega)]
        simp [List.getD, List.getElem?_append_left hj]
      have ⟨f2, n2⟩ := ih h f1 fun j hj => by
        rw [n1, Nat.add_assoc, new _ (by omega)]
        simp [List.getD, List.getElem?_append_right]
      exact ⟨f2, by omega⟩

/-- The clauses, and the bits that are known, for a claim. They contradict each other if it holds. -/
structure Problem where
  families : List Family
  known : List Known

/-- Rows used to express the limits on the initial registers. -/
def conditionRows : List Cond → Regs → List Word
  | [], _ => []
  | .eq _ _ :: rest, r => conditionRows rest r
  | .below reg value :: rest, r =>
    value :: opRows .sltu (read r reg) value ++ conditionRows rest r

/-- Add the clauses for the conditions to the initial state. -/
def conditions : List Cond → State → State
  | [], s => s
  | .eq reg value :: rest, s =>
    conditions rest { s with known := .value (s.row reg.toNat) value :: s.known }
  | .below reg value :: rest, s =>
    let z := s.next + 1
    let (fs, ks) := (opFamilies .sltu (s.row reg.toNat) s.next z).getD ([], [])
    conditions rest { s with
      next := s.next + 4
      families := fs ++ s.families
      known := .value s.next value :: .value z 1#32 :: ks ++ s.known }

/-- The start: register `i` is in row `i`, and `x0` is zero. -/
def start (assume : List Cond) : Option State :=
  some (conditions assume { row := id, next := 32, families := [], known := [.value 0 0#32], results := [], constants := [] })

/--
The registers that have to be compared bit by bit, because they end up in different rows. The
return address `x1` is always compared, as it is the place to which the code returns.
-/
def toCompare (c : Claim) (a b : Nat → Nat) : List Nat :=
  (List.range 32).filter fun i =>
    a i != b i && (i == 1 || !c.mayDiffer.any fun reg => reg.toNat == i)

/-- Rows from `next` on hold the bits in which the compared registers differ. -/
def diffFamilies (a b : Nat → Nat) (next : Nat) : List Nat → List Family
  | [] => []
  | i :: rest => xorFamilies (a i) (b i) next ++ diffFamilies a b (next + 1) rest

/-- The clause that says some bit is set in the `count` rows from `next` on. -/
def goal (next count : Nat) : Family where
  count := 1
  fixed := (List.range count).flatMap fun k => (List.range 32).map fun bit => ⟨next + k, bit, true⟩

def problem (c : Claim) : Option Problem :=
  match instructions c.left, instructions c.right, start c.assume with
  | some left, some right, some s =>
    match steps s left with
    | some a =>
      match steps { a with row := s.row } right with
      | some b =>
        let regs := toCompare c a.row b.row
        some {
          families := goal b.next regs.length :: diffFamilies a.row b.row b.next regs ++ b.families
          known := b.known }
      | none => none
    | none => none
  | _, _, _ => none

/-- The smallest `depth` with `count ≤ 2 ^ depth`. -/
def depthFor (count : Nat) : Nat := if count ≤ 1 then 0 else (count - 1).log2 + 1

/--
Whether these steps show that the clauses for the claim contradict each other. There has to be room
for the clause families and for the derived clauses: `2 ^ room` and `2 ^ depth`.
-/
noncomputable def check (c : Claim) (room depth : Nat) (proof : Proof) : Bool :=
  (problem c).rec false fun p =>
    (Families.ofList room 0 p.families).force fun fs =>
      Sat.force (Known.allFalseLits p.known) fun known => proof.check fs.clause known depth

theorem conditions_fits {assume : List Cond} {s : State} {rows : Nat → Word} {r : Regs}
    (fits : s.Fits rows r) (hr : ∀ cond ∈ assume, cond.Holds r)
    (new : ∀ j < (conditionRows assume r).length,
      rows (s.next + j) = (conditionRows assume r).getD j 0#32) :
    (conditions assume s).Fits rows r ∧
      (conditions assume s).next = s.next + (conditionRows assume r).length := by
  induction assume generalizing s with
  | nil => exact ⟨fits, by simp [conditions, conditionRows]⟩
  | cons cond rest ih =>
    cases cond with
    | eq reg value =>
      simp only [conditions, conditionRows]
      apply ih
      · exact ⟨fits.row, fits.families, fun k hk => by
          cases hk with
          | head => exact Known.value_holds ((fits.row reg).trans (hr _ (.head _)))
          | tail _ hk => exact fits.known k hk, fits.results, fits.constants⟩
      · exact fun c hc => hr c (.tail _ hc)
      · exact new
    | below reg value =>
      have hv : rows s.next = value := new 0 (by simp [conditionRows])
      have hn : ∀ j < opSize .sltu,
          rows (s.next + 1 + j) = (opRows .sltu (rows (s.row reg.toNat)) (rows s.next)).getD j 0#32 := by
        intro j hj
        have hj : j < 3 := by simpa [opSize] using hj
        rw [fits.row, hv]
        have h := new (j + 1) (by simp only [conditionRows, List.length_cons, List.length_append, length_opRows, opSize] <;> omega)
        simp only [conditionRows, List.getD] at h
        rw [List.getElem?_append_left (by simp [length_opRows, opSize]; omega)] at h
        simpa [List.getD, Nat.add_assoc, Nat.add_comm 1 j] using h
      have ⟨hf, hk⟩ := opFamilies_hold (op := .sltu) rfl hn
      have hval : rows (s.next + 1) = 1#32 := by
        have h := hn 0 (by decide)
        have hlt : (read r reg).ult value = true := by
          simpa [Cond.Holds, BitVec.ult] using hr _ (.head _)
        simpa [fits.row, hv, opRows, RV32.Op.eval, hlt] using h
      simp only [conditions, conditionRows]
      have result := ih (s := { s with
          next := s.next + 4
          families := ((opFamilies .sltu (s.row reg.toNat) s.next (s.next + 1)).getD ([], [])).1 ++ s.families
          known := .value s.next value :: .value (s.next + 1) 1#32 ::
            ((opFamilies .sltu (s.row reg.toNat) s.next (s.next + 1)).getD ([], [])).2 ++ s.known })
        (by
          refine ⟨fits.row, ?_, ?_, fits.results, fits.constants⟩
          · intro f h
            simp only [opFamilies, Option.getD_some] at h
            rcases List.mem_append.mp h with h | h
            · exact hf f h
            · exact fits.families f h
          · intro k h
            simp only [opFamilies, Option.getD_some] at h
            rcases List.mem_cons.mp h with rfl | h
            · exact Known.value_holds hv
            rcases List.mem_cons.mp h with rfl | h
            · exact Known.value_holds hval
            rcases List.mem_append.mp h with h | h
            · exact hk k h
            · exact fits.known k h)
        (fun c hc => hr c (.tail _ hc))
        (by
          intro j hj
          have h := new (4 + j) (by simp only [conditionRows, List.length_cons, List.length_append, length_opRows, opSize] <;> omega)
          simp only [conditionRows, List.getD] at h
          rw [List.getElem?_append_right (by simp [length_opRows, opSize])] at h
          simpa [List.getD, length_opRows, opSize, Nat.add_assoc] using h)
      simp only [opFamilies, Option.getD_some] at result ⊢
      refine ⟨result.1, ?_⟩
      simp only [List.length_append, List.length_cons, length_opRows, opSize]
      omega

theorem start_fits {assume : List Cond} {s : State} {rows : Nat → Word} {r : Regs}
    (h : start assume = some s) (hr : ∀ cond ∈ assume, cond.Holds r)
    (hrows : ∀ i : Reg, rows i.toNat = read r i)
    (new : ∀ j < (conditionRows assume r).length,
      rows (32 + j) = (conditionRows assume r).getD j 0#32) :
    s.Fits rows r ∧ s.next = 32 + (conditionRows assume r).length := by
  cases h
  exact conditions_fits ⟨hrows, by simp, by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    exact Known.value_holds (hrows 0#5), by simp, by simp⟩ hr new

theorem diffFamilies_hold {rows : Nat → Word} {a b : Nat → Nat} {next : Nat} {regs : List Nat}
    (h : ∀ k (hk : k < regs.length), rows (next + k) = rows (a regs[k]) ^^^ rows (b regs[k])) :
    ∀ f ∈ diffFamilies a b next regs, f.Holds rows := by
  induction regs generalizing next with
  | nil =>
    intro f hf
    cases hf
  | cons i rest ih =>
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact xorFamilies_hold (h 0 (by simp)) f hf
    · refine ih (fun k hk => ?_) f hf
      have := h (k + 1) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem goal_holds {rows : Nat → Word} {next count k : Nat} (hk : k < count)
    (h : rows (next + k) ≠ 0#32) : (goal next count).Holds rows := by
  intro i hi
  have : i = 0 := by
    have : i < 1 := hi
    omega
  subst this
  have ⟨bit, hbit, one⟩ : ∃ bit < 32, (rows (next + k)).getLsbD bit = true := by
    apply Classical.byContradiction
    intro none
    refine h (BitVec.eq_of_getLsbD_eq fun bit hbit => ?_)
    cases hb : (rows (next + k)).getLsbD bit
    · simp
    · exact absurd ⟨bit, hbit, hb⟩ none
  refine .inl ⟨⟨next + k, bit, true⟩, ?_, hbit, one⟩
  simp only [goal, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, hk, bit, hbit, rfl⟩

/-- All rows: initial registers and conditions, both pieces of code, then the differences. -/
def allRows (assume : List Cond) (left right : List Instr) (regs : List Nat) (r : Regs) : List Word :=
  (List.range 32).map (fun i => read r (.ofNat 5 i)) ++ (conditionRows assume r ++ (codeRows left r ++ (codeRows right r ++
    regs.map fun i => read (after left r) (.ofNat 5 i) ^^^ read (after right r) (.ofNat 5 i))))

theorem getD_before {xs ys : List Word} {j : Nat} (h : j < xs.length) :
    (xs ++ ys).getD j 0#32 = xs.getD j 0#32 := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_after {xs ys : List Word} {n j : Nat} (h : n = xs.length) :
    (xs ++ ys).getD (n + j) 0#32 = ys.getD j 0#32 := by
  subst h
  simp [List.getD, List.getElem?_append_right]

/--
The theorem behind every proof made here: if resolution shows that the clauses for the claim
contradict each other, and some input counts, then both pieces of code do the same.
-/
theorem equivalent_of_check (c : Claim) (input : Regs) (allowed : c.Allows input)
    (room depth : Nat) (proof : Proof) (h : check c room depth proof = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun r hr => ?_⟩
  unfold check at h
  cases hp : problem c with
  | none =>
    rw [hp] at h
    cases h
  | some p =>
  rw [hp] at h
  replace h : ((Families.ofList room 0 p.families).force fun fs =>
    Sat.force (Known.allFalseLits p.known) fun known =>
      proof.check fs.clause known depth) = true := h
  rw [Families.force_eq, Sat.force_eq] at h
  unfold problem at hp
  split at hp
  case h_2 => cases hp
  rename_i left right s hleft hright hs
  split at hp
  case h_2 => cases hp
  rename_i a ha
  split at hp
  case h_2 => cases hp
  rename_i b hb
  cases hp
  generalize hregs : toCompare c a.row b.row = regs at h
  let rows : Nat → Word := fun q => (allRows c.assume left right regs r).getD q 0#32
  -- what the rows hold
  have inputs (i : Reg) : rows i.toNat = read r i := by
    have := i.isLt
    simp only [rows, allRows]
    rw [getD_before (by simpa using this)]
    simp [List.getD, this]
  have ⟨fs, ns⟩ := start_fits hs hr inputs (fun j hj => by
    simp only [rows, allRows]
    rw [getD_after (by simp), getD_before hj])
  have ⟨fa, na⟩ := steps_fits ha fs fun j hj => by
    simp only [rows, allRows]
    rw [ns, Nat.add_assoc, getD_after (by simp), getD_after rfl, getD_before hj]
  have ⟨fb, nb⟩ := steps_fits (r := r) hb ⟨fs.row, fa.families, fa.known, fa.results, fa.constants⟩ fun j hj => by
    simp only [rows, allRows]
    rw [na, ns, Nat.add_assoc, Nat.add_assoc, getD_after (by simp), getD_after rfl, getD_after rfl, getD_before hj]
  have differences (k : Nat) (hk : k < regs.length) : rows (b.next + k) =
      read (after left r) (.ofNat 5 regs[k]) ^^^ read (after right r) (.ofNat 5 regs[k]) := by
    simp only [rows, allRows]
    rw [nb]
    simp only [na, ns, Nat.add_assoc]
    rw [getD_after (by simp), getD_after rfl, getD_after rfl, getD_after rfl]
    simp [List.getD, hk]
  have small (i : Nat) (hi : i ∈ regs) : i < 32 := by
    subst hregs
    simp only [toCompare, List.mem_filter, List.mem_range] at hi
    exact hi.1
  -- no compared register can differ
  have same (i : Reg) (hi : i.toNat ∈ regs) : read (after left r) i = read (after right r) i := by
    apply Classical.byContradiction
    intro differ
    obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hi
    refine Proof.sound (truth := bits rows) (Families.holds_ofList room 0 ?_)
      (Known.allFalse fb.known) h
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · refine goal_holds hk ?_
      rw [differences k hk, hik]
      simpa using differ
    · rcases List.mem_append.1 hf with hf | hf
      · refine diffFamilies_hold (fun k hk => ?_) f hf
        have hs := small _ (List.getElem_mem hk)
        have ea := fa.row (.ofNat 5 regs[k])
        have eb := fb.row (.ofNat 5 regs[k])
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at ea eb
        rw [differences k hk, ea, eb]
      · exact fb.families f hf
  have equal (i : Reg) (hi : i = 1#5 ∨ i ∉ c.mayDiffer) :
      read (after left r) i = read (after right r) i := by
    by_cases hrow : a.row i.toNat = b.row i.toNat
    · rw [← fa.row i, ← fb.row i, hrow]
    · refine same i ?_
      subst hregs
      simp only [toCompare, List.mem_filter, List.mem_range]
      refine ⟨i.isLt, ?_⟩
      rcases hi with rfl | hi
      · simpa using hrow
      · simp [hrow]
        right
        intro reg hreg he
        exact hi (BitVec.eq_of_toNat_eq he ▸ hreg)
  refine ⟨_, _, returns_of_instructions hleft r, returns_of_instructions hright r, ?_,
    fun i hi => equal i (.inr hi)⟩
  rw [equal 1#5 (.inl rfl)]

end Matchmark.Prove.Sat
