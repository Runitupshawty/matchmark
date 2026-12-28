/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Index
import Matchmark.Prove.Sat.Offset
import Matchmark.Prove.Sat.Operations

/-!
# One instruction on unknown inputs

`step` does an instruction that calculates: the numbers it puts in new rows get clauses, and the
register it writes is then in another row. What was calculated before is not calculated again. Numbers
that are the same in every run are calculated right away, without clauses. So are sums that a row holds
already, and the difference of two numbers that start from the same row.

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
  | .branch .. | .jump .. | .load .. | .store .. | .ret => []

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

theorem Result.Matches.holds {d : Result} {op : Op} {x y : Nat} {rows : Nat → Word}
    (hm : d.Matches op x y) (h : d.Holds rows) : rows d.z = op.eval (rows x) (rows y) := by
  rcases hm with ⟨rfl, (⟨rfl, rfl⟩ | ⟨hc, rfl, rfl⟩)⟩
  · exact h
  · exact h.trans (eval_swap hc _ _)

/-- A row with a known constant value. -/
structure Constant where
  value : Word
  row : Nat

def Constant.Holds (c : Constant) (rows : Nat → Word) : Prop := rows c.row = c.value

/-- What can be said about a result without clauses. -/
inductive Short where
  /-- it is the number in this row -/
  | row (z : Nat)
  /-- it is this number, in every run -/
  | number (value : Word)

def Short.Holds (rows : Nat → Word) (result : Word) : Short → Prop
  | .row z => rows z = result
  | .number value => value = result

/-- Whether the operation gives back its first number if the second one is `b`. -/
def keepsFirst (op : Op) (b : Word) : Bool :=
  match op with
  | .add | .sub | .xor | .or => b == 0#32
  -- only the lowest five bits count
  | .sll | .srl | .sra => b &&& 31#32 == 0#32
  | .and => b == 0xffffffff#32
  | .slt | .sltu | .mul | .mulh | .mulhsu | .mulhu | .div | .divu | .rem | .remu => false

theorem eval_of_keepsFirst {op : Op} {b : Word} (h : keepsFirst op b = true) (a : Word) :
    op.eval a b = a := by
  cases op <;> simp_all [keepsFirst, Op.eval, BitVec.sshiftRight'] <;> exact BitVec.and_allOnes

/--
The result of an operation on the numbers in rows `x` and `y`, if it needs no clauses. `a` and `b` are
these numbers, where they are known.
-/
def short (op : Op) (x y : Nat) : (a b : Option Word) → Option Short
  | some a, some b => some (.number (op.eval a b))
  | none, some b => if keepsFirst op b then some (.row x) else none
  | some a, none => if commutative op && keepsFirst op a then some (.row y) else none
  | none, none => if x = y then
      match op with
      | .xor | .sub | .slt | .sltu | .rem | .remu => some (.number 0#32)
      | .and | .or => some (.row x)
      | _ => none
    else none

theorem short_holds {op : Op} {x y : Nat} {a b : Option Word} {out : Short} {rows : Nat → Word}
    (h : short op x y a b = some out) (ha : ∀ v, a = some v → rows x = v)
    (hb : ∀ v, b = some v → rows y = v) : out.Holds rows (op.eval (rows x) (rows y)) := by
  unfold short at h
  split at h
  · cases h
    simp [Short.Holds, ha _ rfl, hb _ rfl]
  · split at h
    · rename_i keeps
      cases h
      simp [Short.Holds, hb _ rfl, eval_of_keepsFirst keeps]
    · cases h
  · split at h
    · rename_i keeps
      simp only [Bool.and_eq_true] at keeps
      cases h
      rw [ha _ rfl, eval_swap keeps.1]
      exact (eval_of_keepsFirst keeps.2 _).symm
    · cases h
  · split at h
    · rename_i same
      subst y
      cases op <;> cases out <;> simp_all [Op.eval, Short.Holds, BitVec.xor_self,
        BitVec.sub_self, BitVec.and_self, BitVec.or_self, BitVec.slt, BitVec.ult, BitVec.srem_self, BitVec.umod_self]
    · cases h

/-- For every register the row that holds what it holds. -/
abbrev Rows := Index (Nat × Nat)

namespace Rows

/-- The row of register `i`. -/
def rowOf (t : Rows) (i : Nat) : Nat := (Index.find t i).getD 0

instance : CoeFun Rows fun _ => Nat → Nat := ⟨rowOf⟩

/-- Register `i` is in the row with place `i` in the list. -/
def of (rows : List Nat) : Rows := Index.ofList 5 rows

theorem of_apply (rows : List Nat) (i : Nat) : of rows i = rows.getD i 0 := by
  simp [rowOf, of, Index.find_ofList]

end Rows

/-- Where things stand in a run on unknown inputs. -/
structure State where
  row : Rows
  /-- the number of rows so far -/
  next : Nat
  families : List Family
  known : List Known
  /-- what was calculated, by the sum of the two rows that it was calculated from -/
  results : Index Result
  /-- the known numbers, each of them by its row and by its value -/
  constants : Index Constant
  /-- the sums with a constant, each by its row, and by the row that it starts from and its constant -/
  sums : Index Offset

/-- Register `rd` is now in row `z`. Nothing is ever written to `x0`. -/
def setRow (row : Rows) (rd : Reg) (z : Nat) : Rows :=
  if rd.toNat = 0 then row else Index.put row z rd.toNat

/-- One more known number. -/
def learn (constants : Index Constant) (c : Constant) : Index Constant :=
  (constants.add c c.row).add c c.value.toNat

/-- The number in row `x`, if it is the same in every run. -/
def State.number (s : State) (x : Nat) : Option Word :=
  ((s.constants.get x).find? fun c => c.row == x).map (·.value)

/-- A row that holds this number in every run. -/
def State.holding (s : State) (value : Word) : Option Nat :=
  ((s.constants.get value.toNat).find? fun c => decide (c.value = value)).map (·.row)

/-- The row with the result of this operation, if it was calculated before. -/
def State.calculated (s : State) (op : Op) (x y : Nat) : Option Nat :=
  ((s.results.get (x + y)).find? fun d => decide (d.Matches op x y)).map (·.z)

/-- The result of an operation on the numbers in rows `x` and `y`, as far as it needs no clauses. -/
def State.short (s : State) (op : Op) (x y : Nat) (a b : Option Word) : Option Short :=
  match Sat.short op x y a b with
  | some out => some out
  | none =>
    match Offset.result s.sums op x y a b with
    | some (base, plus) => (Offset.find s.sums base plus).map .row
    | none =>
      match op with
      | .sub => (Offset.difference s.sums x y).map .number
      | _ => none

/--
Register `rd` gets a result that needs no clauses. A number goes into row `fresh`, unless there is a row
with this number already. `next` is the number of rows from then on.
-/
def State.take (s : State) (rd : Reg) (fresh next : Nat) : Short → State
  | .row z => { s with row := setRow s.row rd z, next }
  | .number value =>
    match s.holding value with
    | some z => { s with row := setRow s.row rd z, next }
    | none => { s with
      row := setRow s.row rd fresh
      next
      known := .value fresh value :: s.known
      constants := learn s.constants ⟨value, fresh⟩ }

def step (s : State) : Instr → Option State
  | .reg op rd rs1 rs2 =>
    let x := s.row rs1.toNat
    let y := s.row rs2.toNat
    let a := s.number x
    let b := s.number y
    match s.short op x y a b with
    | some out => some (s.take rd s.next (s.next + opSize op) out)
    | none =>
    match s.calculated op x y with
    | some z => some { s with row := setRow s.row rd z, next := s.next + opSize op }
    | none =>
      (opFamilies op x y s.next).map fun (fs, ks) =>
        Offset.learn s.sums s.next (Offset.result s.sums op x y a b) fun sums =>
          { row := setRow s.row rd s.next
            next := s.next + opSize op
            families := fs ++ s.families
            known := ks ++ s.known
            results := s.results.add ⟨op, x, y, s.next⟩ (x + y)
            constants := s.constants
            sums }
  | .imm op rd rs1 value =>
    let x := s.row rs1.toNat
    let a := s.number x
    match s.short op x s.next a (some value) with
    | some out => some (s.take rd (s.next + 1) (s.next + (opSize op + 1)) out)
    | none =>
    let c := s.holding value
    let y := c.getD s.next
    match s.calculated op x y with
    | some z => some { s with row := setRow s.row rd z, next := s.next + (opSize op + 1) }
    | none =>
      (opFamilies op x y (s.next + 1)).map fun (fs, ks) =>
        Offset.learn s.sums (s.next + 1) (Offset.result s.sums op x s.next a (some value)) fun sums =>
          { row := setRow s.row rd (s.next + 1)
            next := s.next + (opSize op + 1)
            families := fs ++ s.families
            known := (if c.isSome then [] else [.value s.next value]) ++ ks ++ s.known
            results := s.results.add ⟨op, x, y, s.next + 1⟩ (x + y)
            constants := if c.isSome then s.constants else learn s.constants ⟨value, s.next⟩
            sums }
  | .lui rd value => some (s.take rd s.next (s.next + 1) (.number value))
  | .branch .. | .jump .. | .load .. | .store .. | .ret => none

/-- What the state says is true when the rows hold these numbers and the registers hold `r`. -/
structure State.Fits (s : State) (rows : Nat → Word) (r : Regs) : Prop where
  row : ∀ i : Reg, rows (s.row i.toNat) = read r i
  families : ∀ f ∈ s.families, f.Holds rows
  known : ∀ k ∈ s.known, k.Holds rows
  results : ∀ d ∈ s.results, d.Holds rows
  constants : ∀ c ∈ s.constants, c.Holds rows
  sums : ∀ o ∈ s.sums, o.Holds rows

theorem setRow_fits {row : Rows} {rows : Nat → Word} {r : Regs} {rd : Reg} {z : Nat} {v : Word}
    (h : ∀ i : Reg, rows (row i.toNat) = read r i) (hz : rows z = v) (i : Reg) :
    rows (setRow row rd z i.toNat) = read (write r rd v) i := by
  unfold setRow
  by_cases h0 : rd = 0#5
  · subst h0
    have : read (write r 0#5 v) i = read r i := by
      by_cases hi : i = 0#5 <;> simp [RV32.read, RV32.write, hi]
    simpa [this] using h i
  · have : rd.toNat ≠ 0 := fun hn => h0 (BitVec.eq_of_toNat_eq (by simpa using hn))
    rw [ite_eq_right this, Rows.rowOf, Index.find_put]
    by_cases hi : i = rd
    · subst hi
      simp [hz, RV32.read, RV32.write, h0]
    · have : i.toNat ≠ rd.toNat := fun hn => hi (BitVec.eq_of_toNat_eq hn)
      rw [ite_eq_right this]
      simpa [Rows.rowOf, RV32.read, RV32.write, hi] using h i

theorem State.Fits.number {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {x : Nat}
    {v : Word} (h : s.number x = some v) : rows x = v := by
  simp only [State.number, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  have same : c.row = x := by simpa using List.find?_some hc
  exact same ▸ fits.constants c (Index.mem_of_mem_get (List.mem_of_find?_eq_some hc))

theorem State.Fits.holding {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {z : Nat}
    {v : Word} (h : s.holding v = some z) : rows z = v := by
  simp only [State.holding, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  have same : c.value = v := by simpa using List.find?_some hc
  exact same ▸ fits.constants c (Index.mem_of_mem_get (List.mem_of_find?_eq_some hc))

theorem State.Fits.calculated {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r)
    {op : Op} {x y z : Nat} (h : s.calculated op x y = some z) : rows z = op.eval (rows x) (rows y) := by
  simp only [State.calculated, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  have same : d.Matches op x y := by simpa using List.find?_some hd
  exact same.holds (fits.results d (Index.mem_of_mem_get (List.mem_of_find?_eq_some hd)))

theorem State.Fits.short {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {x y : Nat} {a b : Option Word} {out : Short} (h : s.short op x y a b = some out)
    (ha : ∀ v, a = some v → rows x = v) (hb : ∀ v, b = some v → rows y = v) :
    out.Holds rows (op.eval (rows x) (rows y)) := by
  unfold State.short at h
  split at h
  · rename_i ho
    cases h
    exact short_holds ho ha hb
  split at h
  · rename_i base plus hr
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨z, hz, rfl⟩ := h
    exact (Offset.find_holds fits.sums hz).trans (Offset.result_holds fits.sums hr ha hb).symm
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact (Offset.difference_holds fits.sums hd).symm
  · cases h

/-- What is known stays true if one more number is known. -/
theorem learn_holds {constants : Index Constant} {rows : Nat → Word} {c : Constant} (hc : c.Holds rows)
    (h : ∀ d ∈ constants, d.Holds rows) : ∀ d ∈ learn constants c, d.Holds rows := fun d hd => by
  rcases Index.mem_add hd with rfl | hd
  · exact hc
  · rcases Index.mem_add hd with rfl | hd
    · exact hc
    · exact h d hd

theorem State.Fits.take {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {rd : Reg}
    {fresh next : Nat} {out : Short} {v : Word} (hf : rows fresh = v) (ho : out.Holds rows v) :
    (s.take rd fresh next out).Fits rows (write r rd v) ∧ (s.take rd fresh next out).next = next := by
  cases out with
  | row z =>
    exact ⟨⟨setRow_fits fits.row ho, fits.families, fits.known, fits.results, fits.constants, fits.sums⟩,
      rfl⟩
  | number value =>
    have ho : value = v := ho
    subst ho
    simp only [State.take]
    split
    · rename_i z hz
      exact ⟨⟨setRow_fits fits.row (fits.holding hz), fits.families, fits.known, fits.results,
        fits.constants, fits.sums⟩, rfl⟩
    · refine ⟨⟨setRow_fits fits.row hf, fits.families, fun k hk => ?_, fits.results,
        learn_holds hf fits.constants, fits.sums⟩, rfl⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Known.value_holds hf
      · exact fits.known k hk

theorem step_fits {s s' : State} {i : Instr} {rows : Nat → Word} {r : Regs}
    (h : step s i = some s') (fits : s.Fits rows r)
    (new : ∀ j < (newRows r i).length, rows (s.next + j) = (newRows r i).getD j 0#32) :
    s'.Fits rows (exec r i) ∧ s'.next = s.next + (newRows r i).length := by
  cases i with
  | reg op rd rs1 rs2 =>
    simp only [step] at h
    split at h
    · rename_i out ho
      cases h
      have hz : rows s.next = op.eval (read r rs1) (read r rs2) := new 0 (by simp [newRows, opRows])
      have ho := fits.short ho (fun v => fits.number) (fun v => fits.number)
      rw [fits.row, fits.row] at ho
      have ⟨h1, h2⟩ := fits.take (rd := rd) (next := s.next + opSize op) hz ho
      exact ⟨h1, by simpa only [newRows, length_opRows] using h2⟩
    split at h
    · rename_i z hd
      have hz := fits.calculated hd
      cases h
      simp only [newRows, length_opRows]
      refine ⟨⟨setRow_fits fits.row ?_, fits.families, fits.known, fits.results, fits.constants, fits.sums⟩,
        trivial⟩
      simpa [fits.row] using hz
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs, ks⟩, hf, rfl⟩ := h
      simp only [newRows, length_opRows] at new ⊢
      have ⟨h1, h2⟩ := opFamilies_hold hf (rows := rows) (by rw [fits.row, fits.row]; exact new)
      have hz : rows s.next = op.eval (read r rs1) (read r rs2) := by
        simpa [opRows] using new 0 (by cases op <;> decide)
      obtain ⟨sums, holds, he⟩ := Offset.learn_holds (α := State) fits.sums
        (z := s.next) (sum := Offset.result s.sums op (s.row rs1.toNat) (s.row rs2.toNat)
          (s.number (s.row rs1.toNat)) (s.number (s.row rs2.toNat))) fun base plus hr => by
        rw [hz, ← fits.row, ← fits.row]
        exact Offset.result_holds fits.sums hr (fun v => fits.number) (fun v => fits.number)
      rw [he]
      refine ⟨⟨setRow_fits fits.row (new 0 (by cases op <;> decide)), ?_, ?_, ?_, fits.constants, holds⟩, rfl⟩
      · exact fun f hf => (List.mem_append.1 hf).elim (h1 f) (fits.families f)
      · exact fun k hk => (List.mem_append.1 hk).elim (h2 k) (fits.known k)
      · intro d hd
        rcases Index.mem_add hd with rfl | hd
        · simpa [Result.Holds, fits.row, opRows] using new 0 (by cases op <;> decide)
        · exact fits.results d hd
  | imm op rd rs1 value =>
    simp only [step] at h
    split at h
    · rename_i out ho
      cases h
      have hv : rows s.next = value := new 0 (by simp [newRows])
      have hz : rows (s.next + 1) = op.eval (read r rs1) value := new 1 (by simp [newRows, opRows])
      have ho := fits.short ho (fun v => fits.number) (fun v h => hv.trans (Option.some.inj h))
      rw [fits.row, hv] at ho
      have ⟨h1, h2⟩ := fits.take (rd := rd) (next := s.next + (opSize op + 1)) hz ho
      exact ⟨h1, by simpa only [newRows, List.length_cons, length_opRows] using h2⟩
    generalize hc : s.holding value = c at h
    have hv : rows (c.getD s.next) = value := by
      cases c with
      | none => simpa [newRows] using new 0 (by simp [newRows])
      | some c => exact fits.holding hc
    split at h
    · rename_i z hd
      have hz := fits.calculated hd
      cases h
      simp only [newRows, List.length_cons, length_opRows]
      refine ⟨⟨setRow_fits fits.row ?_, fits.families, fits.known, fits.results, fits.constants, fits.sums⟩,
        trivial⟩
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
      have hn : rows s.next = value := by simpa using new 0 (by simp)
      have hz : rows (s.next + 1) = op.eval (read r rs1) value := by
        simpa [opRows] using new' 0 (by cases op <;> decide)
      obtain ⟨sums, holds, he⟩ := Offset.learn_holds (α := State) fits.sums
        (z := s.next + 1) (sum := Offset.result s.sums op (s.row rs1.toNat) s.next
          (s.number (s.row rs1.toNat)) (some value)) fun base plus hr => by
        have := Offset.result_holds fits.sums hr (fun v => fits.number) fun v h => hn.trans (Option.some.inj h)
        rwa [hn, fits.row, ← hz] at this
      rw [he]
      refine ⟨⟨setRow_fits fits.row (new' 0 (by cases op <;> decide)), ?_, ?_, ?_, ?_, holds⟩, rfl⟩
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
        rcases Index.mem_add hd with rfl | hd
        · simpa [Result.Holds, fits.row, hv, opRows] using new' 0 (by cases op <;> decide)
        · exact fits.results d hd
      · cases c with
        | none => exact learn_holds hv fits.constants
        | some c => exact fits.constants
  | lui rd value =>
    cases h
    exact fits.take (new 0 (by simp [newRows])) rfl
  | branch _ _ _ _ => cases h
  | jump _ => cases h
  | load _ _ _ _ => cases h
  | store _ _ _ _ => cases h
  | ret => cases h

end Matchmark.Prove.Sat
