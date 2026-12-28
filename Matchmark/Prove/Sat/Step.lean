/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Index
import Matchmark.Prove.Sat.Total
import Matchmark.Prove.Sat.Operations

/-!
# One instruction on unknown inputs

`step` does an instruction that calculates: the numbers it puts in new rows get clauses, and the
register it writes is then in another row. What was calculated before is not calculated again. Numbers
that are the same in every run are calculated right away, without clauses. So are sums that a row holds
already, in whichever order they are added up, and sums where only a constant is left.

`step_fits` says that this is right: with the numbers of a real run in the new rows, all clauses are
true, and the rows hold what the registers hold after the instruction.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The numbers that an instruction puts in new rows. -/
def newRows (r : Regs) : Instr → List Word
  | .reg op _ rs1 rs2 => opRows op (read r rs1) (read r rs2)
  | .imm op _ rs1 value => value :: immRows op (read r rs1) value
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

/-- For every register, and behind them for every cell of memory, the row that holds what is in it. -/
abbrev Rows := Index (Nat × Nat)

namespace Rows

/-- The row of register `i`, or of cell `i - 32`. -/
def rowOf (t : Rows) (i : Nat) : Nat := (Index.find t i).getD 0

instance : CoeFun Rows fun _ => Nat → Nat := ⟨rowOf⟩

/-- Register `i`, or cell `i - 32`, is in the row with place `i` in the list. -/
def of (rows : List Nat) : Rows := Index.ofList (depthFor rows.length) rows

theorem of_apply (rows : List Nat) (i : Nat) : of rows i = rows.getD i 0 := by
  simp [rowOf, of, Index.find_ofList]

theorem put_apply (t : Rows) (z i j : Nat) : rowOf (Index.put t z i) j = if j = i then z else t j := by
  rw [rowOf, Index.find_put]
  split <;> rfl

end Rows

/-- Where things stand in a run on unknown inputs. -/
structure State where
  row : Rows
  /-- the number of rows so far -/
  next : Nat
  families : List Family
  known : List Known
  /-- what was calculated and is no sum, by the sum of the two rows that it was calculated from -/
  results : Index Result
  /-- the totals of the numbers that are sums or the same in every run, each by its row and by the total -/
  sums : Index Summed

/-- Register `rd` is now in row `z`. Nothing is ever written to `x0`. -/
def setRow (row : Rows) (rd : Reg) (z : Nat) : Rows :=
  if rd.toNat = 0 then row else Index.put row z rd.toNat

/-- A row that holds this number in every run. -/
def State.holding (s : State) (value : Word) : Option Nat := Total.find s.sums value.toNat

/-- The row with the result of this operation, if it was calculated before and is no sum. -/
def State.calculated (s : State) (op : Op) (x y : Nat) : Option Nat :=
  (Index.first (fun d => decide (d.Matches op x y)) (s.results.get (x + y))).map (·.z)

/--
The result of an operation on the numbers in rows `x` and `y`: what it is without clauses, or else its total, if it is
a sum. `a` and `b` are the totals of the two numbers.
-/
def State.short (s : State) (op : Op) (x y : Nat) (a b : Option Nat) : Short ⊕ Option Nat :=
  match Total.result op a b with
  | some t =>
    ready t fun t =>
      match Total.number t with
      | some value => .inl (.number value)
      | none =>
        match Total.find s.sums t with
        | some z => .inl (.row z)
        | none => .inr (some t)
  | none =>
    match Sat.short op x y (a.bind Total.number) (b.bind Total.number) with
    | some out => .inl out
    | none => .inr none

/-- Row `row` holds this number in every run. -/
def State.knowing (s : State) (row : Nat) (value : Word) : State :=
  { s with known := .value row value :: s.known, sums := Total.learn s.sums row value.toNat }

/--
Register `rd` gets a result that needs no clauses. A number goes into row `fresh`, unless there is a row
with this number already. `next` is the number of rows from then on.
-/
def State.take (s : State) (rd : Reg) (fresh next : Nat) : Short → State
  | .row z => { s with row := setRow s.row rd z, next }
  | .number value =>
    match s.holding value with
    | some z => { s with row := setRow s.row rd z, next }
    | none => { s.knowing fresh value with row := setRow s.row rd fresh, next }

/--
Register `rd` gets a result that goes into row `z`, and `new` has the clauses for it. `next` is the number of rows from
then on.
-/
def State.fresh (s : State) (rd : Reg) (z next : Nat) (results : Index Result) (sums : Index Summed)
    (new : Option (List Family × List Known)) : Option State :=
  new.map fun (fs, ks) =>
    { row := setRow s.row rd z
      next
      families := fs ++ s.families
      known := ks ++ s.known
      results
      sums }

/--
Register `rd` gets the result of an operation on the numbers in rows `x` and `y`: the row where it is, if it was
calculated before, and otherwise row `z`. `total` is its total, if it is a sum that is in no row.
-/
def State.calculate (s : State) (op : Op) (rd : Reg) (x y : Nat) (total : Option Nat) (z next : Nat)
    (new : Option (List Family × List Known)) : Option State :=
  match total with
  | some t => s.fresh rd z next s.results (Total.learn s.sums z t) new
  | none =>
    match s.calculated op x y with
    | some z => some { s with row := setRow s.row rd z, next }
    | none => s.fresh rd z next (s.results.add ⟨op, x, y, z⟩ (x + y)) s.sums new

def step (s : State) : Instr → Option State
  | .reg op rd rs1 rs2 =>
    let x := s.row rs1.toNat
    let y := s.row rs2.toNat
    let a := Total.ofRow s.sums x
    let b := Total.ofRow s.sums y
    let next := s.next + opSize op
    match s.short op x y a b with
    | .inl out => some (s.take rd s.next next out)
    | .inr total =>
      s.calculate op rd x y total s.next next
        (regFamilies op x y s.next (a.bind Total.number) (b.bind Total.number))
  | .imm op rd rs1 value =>
    let x := s.row rs1.toNat
    let z := s.next + 1
    let next := s.next + (immSize op + 1)
    match s.short op x s.next (Total.ofRow s.sums x) (some value.toNat) with
    | .inl out => some (s.take rd z next out)
    | .inr total =>
      match s.holding value with
      | some y => s.calculate op rd x y total z next (immFamilies op x y z value)
      | none => (s.knowing s.next value).calculate op rd x s.next total z next (immFamilies op x s.next z value)
  | .lui rd value => some (s.take rd s.next (s.next + 1) (.number value))
  | .branch .. | .jump .. | .load .. | .store .. | .ret => none

/-- What the state says is true when the rows hold these numbers and the registers hold `r`. -/
structure State.Fits (s : State) (rows : Nat → Word) (r : Regs) : Prop where
  row : ∀ i : Reg, rows (s.row i.toNat) = read r i
  families : ∀ f ∈ s.families, f.Holds rows
  known : ∀ k ∈ s.known, k.Holds rows
  results : ∀ d ∈ s.results, d.Holds rows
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

theorem State.Fits.holding {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {z : Nat}
    {v : Word} (h : s.holding v = some z) : rows z = v :=
  (Total.find_holds fits.sums h).trans (Total.value_toNat v)

theorem State.Fits.calculated {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r)
    {op : Op} {x y z : Nat} (h : s.calculated op x y = some z) : rows z = op.eval (rows x) (rows y) := by
  simp only [State.calculated, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  have ⟨same, there⟩ := Index.of_first hd
  exact (of_decide_eq_true same).holds (fits.results d (Index.mem_of_mem_get there))

theorem number_of_total {rows : Nat → Word} {z : Nat} {c : Option Nat}
    (hc : ∀ t, c = some t → rows z = Total.value rows t) (v : Word) (hv : c.bind Total.number = some v) :
    rows z = v := by
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.1 hv
  exact (hc t ht).trans (Total.number_holds hv)

theorem State.Fits.short {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {x y : Nat} {a b : Option Nat} (ha : ∀ t, a = some t → rows x = Total.value rows t)
    (hb : ∀ t, b = some t → rows y = Total.value rows t) :
    (s.short op x y a b).elim (·.Holds rows (op.eval (rows x) (rows y))) fun total =>
      ∀ t, total = some t → op.eval (rows x) (rows y) = Total.value rows t := by
  unfold State.short
  split
  · rename_i t ht
    have sum := Total.result_holds ht ha hb
    rw [ready_eq]
    split
    · rename_i value hv
      exact (sum.trans (Total.number_holds hv)).symm
    · split
      · rename_i z hz
        exact (Total.find_holds fits.sums hz).trans sum.symm
      · exact fun _ h => Option.some.inj h ▸ sum
  · split
    · rename_i out ho
      exact short_holds ho (number_of_total ha) (number_of_total hb)
    · exact nofun

theorem State.Fits.knowing {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {row : Nat}
    {value : Word} (h : rows row = value) : (s.knowing row value).Fits rows r where
  row := fits.row
  families := fits.families
  known k hk := (List.mem_cons.1 hk).elim (fun e => e ▸ Known.value_holds h) (fits.known k)
  results := fits.results
  sums := Total.learn_holds fits.sums (h.trans (Total.value_toNat value).symm)

theorem State.Fits.take {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {rd : Reg}
    {fresh next : Nat} {out : Short} {v : Word} (hf : rows fresh = v) (ho : out.Holds rows v) :
    (s.take rd fresh next out).Fits rows (write r rd v) ∧ (s.take rd fresh next out).next = next := by
  cases out with
  | row z =>
    exact ⟨⟨setRow_fits fits.row ho, fits.families, fits.known, fits.results, fits.sums⟩, rfl⟩
  | number value =>
    have ho : value = v := ho
    subst ho
    simp only [State.take]
    split
    · rename_i z hz
      exact ⟨⟨setRow_fits fits.row (fits.holding hz), fits.families, fits.known, fits.results, fits.sums⟩, rfl⟩
    · have fits := fits.knowing hf
      exact ⟨⟨setRow_fits fits.row hf, fits.families, fits.known, fits.results, fits.sums⟩, rfl⟩

/-- These clauses are true, and so is what they say about known bits. -/
def Hold (rows : Nat → Word) (new : Option (List Family × List Known)) : Prop :=
  ∀ fs ks, new = some (fs, ks) → (∀ f ∈ fs, f.Holds rows) ∧ ∀ k ∈ ks, k.Holds rows

theorem State.Fits.fresh {s s' : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r)
    {rd : Reg} {z next : Nat} {results : Index Result} {sums : Index Summed} {new : Option (List Family × List Known)}
    {value : Word} (h : s.fresh rd z next results sums new = some s') (hz : rows z = value) (hold : Hold rows new)
    (hr : ∀ d ∈ results, d.Holds rows) (hs : ∀ d ∈ sums, d.Holds rows) :
    s'.Fits rows (write r rd value) ∧ s'.next = next := by
  simp only [State.fresh, Option.map_eq_some_iff] at h
  obtain ⟨⟨fs, ks⟩, hf, rfl⟩ := h
  have ⟨h1, h2⟩ := hold fs ks hf
  refine ⟨⟨setRow_fits fits.row hz, ?_, ?_, hr, hs⟩, rfl⟩
  · exact fun f hf => (List.mem_append.1 hf).elim (h1 f) (fits.families f)
  · exact fun k hk => (List.mem_append.1 hk).elim (h2 k) (fits.known k)

theorem State.Fits.calculate {s s' : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {rd : Reg} {x y z next : Nat} {total : Option Nat} {new : Option (List Family × List Known)}
    (h : s.calculate op rd x y total z next new = some s')
    (sum : ∀ t, total = some t → op.eval (rows x) (rows y) = Total.value rows t)
    (hz : rows z = op.eval (rows x) (rows y)) (hold : Hold rows new) :
    s'.Fits rows (write r rd (op.eval (rows x) (rows y))) ∧ s'.next = next := by
  unfold State.calculate at h
  split at h
  · exact fits.fresh h hz hold fits.results (Total.learn_holds fits.sums (hz.trans (sum _ rfl)))
  · split at h
    · rename_i z hz
      cases h
      exact ⟨⟨setRow_fits fits.row (fits.calculated hz), fits.families, fits.known, fits.results, fits.sums⟩, rfl⟩
    · exact fits.fresh h hz hold (fun d hd => (Index.mem_add hd).elim (fun e => e ▸ hz) (fits.results d)) fits.sums

theorem step_fits {s s' : State} {i : Instr} {rows : Nat → Word} {r : Regs}
    (h : step s i = some s') (fits : s.Fits rows r)
    (new : ∀ j < (newRows r i).length, rows (s.next + j) = (newRows r i).getD j 0#32) :
    s'.Fits rows (exec r i) ∧ s'.next = s.next + (newRows r i).length := by
  cases i with
  | reg op rd rs1 rs2 =>
    simp only [step] at h
    simp only [newRows, length_opRows] at new ⊢
    simp only [exec, ← fits.row rs1, ← fits.row rs2] at new ⊢
    have ho := fits.short (op := op) (x := s.row rs1.toNat) (y := s.row rs2.toNat)
      (fun _ => Total.ofRow_holds fits.sums) fun _ => Total.ofRow_holds fits.sums
    split at h
    · rename_i out he
      cases h
      rw [he] at ho
      exact fits.take (new 0 (by cases op <;> decide)) ho
    · rename_i total he
      rw [he] at ho
      exact fits.calculate h ho (new 0 (by cases op <;> decide)) fun _ _ hf =>
        regFamilies_hold hf (number_of_total fun _ => Total.ofRow_holds fits.sums)
          (number_of_total fun _ => Total.ofRow_holds fits.sums) new
  | imm op rd rs1 value =>
    simp only [step] at h
    simp only [newRows, List.length_cons, length_immRows] at new ⊢
    simp only [exec, ← fits.row rs1] at new ⊢
    have hv : rows s.next = value := new 0 (by omega)
    have new : ∀ j < immSize op,
        rows (s.next + 1 + j) = (immRows op (rows (s.row rs1.toNat)) value).getD j 0#32 := fun j hj => by
      rw [Nat.add_assoc, Nat.add_comm 1 j]
      exact new (j + 1) (by omega)
    have hz : rows (s.next + 1) = op.eval (rows (s.row rs1.toNat)) value :=
      (new 0 (by cases op <;> decide)).trans (by cases op <;> rfl)
    have ho := fits.short (op := op) (x := s.row rs1.toNat) (y := s.next) (b := some value.toNat)
      (fun _ => Total.ofRow_holds fits.sums)
      fun _ h => Option.some.inj h ▸ hv.trans (Total.value_toNat value).symm
    rw [hv] at ho
    split at h
    · rename_i out he
      cases h
      rw [he] at ho
      exact fits.take hz ho
    rename_i total he
    rw [he] at ho
    split at h
    · rename_i y hy
      have hy := fits.holding hy
      have := fits.calculate h (hy.symm ▸ ho) (hy.symm ▸ hz) fun _ _ hf => immFamilies_hold hf hy new
      rwa [hy] at this
    · have := (fits.knowing hv).calculate h (hv.symm ▸ ho) (hv.symm ▸ hz) fun _ _ hf => immFamilies_hold hf hv new
      rwa [hv] at this
  | lui rd value =>
    cases h
    exact fits.take (new 0 (by simp [newRows])) rfl
  | branch _ _ _ _ => cases h
  | jump _ => cases h
  | load _ _ _ _ => cases h
  | store _ _ _ _ => cases h
  | ret => cases h

/-! ## What stays as it is -/

/-- Only registers are written, and the cells of memory behind them keep their rows. -/
theorem setRow_behind (row : Rows) (rd : Reg) (z : Nat) {k : Nat} (hk : 32 ≤ k) :
    setRow row rd z k = row k := by
  unfold setRow
  split
  · rfl
  · rw [Rows.put_apply, ite_eq_right (by omega)]

theorem State.take_behind (s : State) (rd : Reg) (fresh next : Nat) (out : Short) {k : Nat} (hk : 32 ≤ k) :
    (s.take rd fresh next out).row k = s.row k := by
  unfold State.take
  split
  · exact setRow_behind _ _ _ hk
  · split <;> exact setRow_behind _ _ _ hk

theorem State.fresh_behind {s s' : State} {rd : Reg} {z next : Nat} {results : Index Result} {sums : Index Summed}
    {new : Option (List Family × List Known)} (h : s.fresh rd z next results sums new = some s') {k : Nat}
    (hk : 32 ≤ k) : s'.row k = s.row k := by
  simp only [State.fresh, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact setRow_behind _ _ _ hk

theorem State.calculate_behind {s s' : State} {op : Op} {rd : Reg} {x y : Nat} {total : Option Nat}
    {z next k : Nat} {new : Option (List Family × List Known)} (h : s.calculate op rd x y total z next new = some s')
    (hk : 32 ≤ k) :
    s'.row k = s.row k := by
  unfold State.calculate at h
  split at h
  · exact State.fresh_behind h hk
  · split at h
    · cases h
      exact setRow_behind _ _ _ hk
    · exact State.fresh_behind h hk

theorem step_behind {s s' : State} {i : Instr} (h : step s i = some s') {k : Nat} (hk : 32 ≤ k) :
    s'.row k = s.row k := by
  cases i with
  | reg op rd rs1 rs2 =>
    simp only [step] at h
    split at h
    · cases h
      exact s.take_behind _ _ _ _ hk
    · exact State.calculate_behind h hk
  | imm op rd rs1 value =>
    simp only [step] at h
    split at h
    · cases h
      exact s.take_behind _ _ _ _ hk
    split at h
    · exact State.calculate_behind h hk
    · exact State.calculate_behind (s := s.knowing s.next value) h hk
  | lui rd value =>
    cases h
    exact s.take_behind _ _ _ _ hk
  | branch _ _ _ _ => cases h
  | jump _ => cases h
  | load _ _ _ _ => cases h
  | store _ _ _ _ => cases h
  | ret => cases h

end Matchmark.Prove.Sat
