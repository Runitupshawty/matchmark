/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Mix
import Matchmark.Prove.Sat.Total
import Matchmark.Prove.Sat.Operations
import Matchmark.Prove.Sat.Span

/-!
# One instruction on unknown inputs

`step` does an instruction that calculates: the numbers it puts in new rows get clauses, and the
register it writes is then in another row. What was calculated before is not calculated again. Numbers
that are the same in every run are calculated right away, without clauses. So are sums that a row holds
already, in whichever order they are added up, and sums where only a constant is left. A difference that cannot be large
gets the bits that are always zero.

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

/-- What was calculated before. Rows never change. -/
inductive Result where
  /-- row `z` holds the result of this operation on the numbers in rows `x` and `y` -/
  | operation (op : Op) (x y z : Nat)
  /-- `t` is the mix of the number in row `z` -/
  | mix (z t : Nat)
  /-- the number in row `z` is below 256 -/
  | byte (z : Nat)
  /-- the number in row `z` is within these limits -/
  | span (z : Nat) (f : Span)

def Result.Holds (rows : Nat → Word) : Result → Prop
  | .operation op x y z => rows z = op.eval (rows x) (rows y)
  | .mix z t => Mix.Of rows t (rows z)
  | .byte z => rows z &&& 255#32 = rows z
  | .span z f => f.Holds rows (rows z).toNat

/-- Operations for which swapping the arguments preserves the answer. -/
def commutative : Op → Bool
  | .add | .xor | .and | .or | .mul | .mulh | .mulhu => true
  | _ => false

theorem eval_swap {op : Op} (h : commutative op = true) (x y : Word) :
    op.eval x y = op.eval y x := by
  cases op <;> simp_all [commutative, Op.eval, BitVec.add_comm, BitVec.xor_comm,
    BitVec.and_comm, BitVec.or_comm, BitVec.mul_comm]

/-- Whether `op'` on rows `x'` and `y'` is `op` on rows `x` and `y`. -/
def Matches (op' : Op) (x' y' : Nat) (op : Op) (x y : Nat) : Prop :=
  op' = op ∧ ((x' = x ∧ y' = y) ∨ (commutative op = true ∧ x' = y ∧ y' = x))

instance (op' : Op) (x' y' : Nat) (op : Op) (x y : Nat) : Decidable (Matches op' x' y' op x y) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

theorem Matches.holds {op op' : Op} {x' y' x y : Nat} (hm : Matches op' x' y' op x y) (rows : Nat → Word) :
    op'.eval (rows x') (rows y') = op.eval (rows x) (rows y) := by
  rcases hm with ⟨rfl, (⟨rfl, rfl⟩ | ⟨hc, rfl, rfl⟩)⟩
  · rfl
  · exact eval_swap hc _ _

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
  /--
  what was calculated: operations that are no sums, by the sum of the two rows that they were calculated from, and
  mixes, each by its row and by the mix, which rows hold a single byte, and how large the results of shifts can be
  -/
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
  (s.results.get (x + y)).findSome? fun
    | .operation op' x' y' z => bif decide (Matches op' x' y' op x y) then some z else none
    | _ => none

/-- The mix of the number in row `x`. `a` is its total. It is `none` if there is no place for this row. -/
def State.mixOf (s : State) (x : Nat) (a : Option Nat) : Option Nat :=
  match a.bind Total.number with
  | some value => some value.toNat
  | none =>
    match (s.results.get x).findSome? fun
      | .mix z t => bif z.beq x then some t else none
      | .byte z => bif z.beq x && x.blt Mix.limit then some (Mix.lowByte x) else none
      | .operation .. | .span .. => none with
    | some t => some t
    | none => bif x.blt Mix.limit then some (Mix.single x) else none

/-- A row that holds the number with this mix. -/
def State.mixed (s : State) (t : Nat) : Option Nat :=
  match (s.results.get (Mix.key t)).findSome? fun
    | .mix z u => bif u.beq t then some z else none
    | _ => none with
  | some z => some z
  | none =>
    match Mix.alone t with
    | some z => some z
    | none => ready (Mix.lastRow t) fun x =>
      (s.results.get x).findSome? fun
        | .byte z => bif x.blt Mix.limit && t.beq (Mix.lowByte x) && z.beq x then some x else none
        | _ => none

/-- What has to be remembered about a result that needs clauses: its total, if it is a sum, and its mix. -/
structure Forms where
  total : Option Nat
  mix : Option Nat

/-- The result of an operation, if it follows from its mix. Otherwise it gets clauses. -/
def State.byMix (s : State) (op : Op) (x y : Nat) (a b total : Option Nat) : Short ⊕ Forms :=
  match Mix.result op (s.mixOf x a) (s.mixOf y b) (a.bind Total.number) (b.bind Total.number) with
  | some t =>
    ready t fun t =>
      match Mix.number t with
      | some value => .inl (.number value)
      | none =>
        match s.mixed t with
        | some z => .inl (.row z)
        | none => .inr ⟨total, some t⟩
  | none => .inr ⟨total, none⟩

/--
The result of an operation on the numbers in rows `x` and `y`: what it is without clauses, or else what to remember
about it. `a` and `b` are the totals of the two numbers.
-/
def State.short (s : State) (op : Op) (x y : Nat) (a b : Option Nat) : Short ⊕ Forms :=
  match Total.result op a b with
  | some t =>
    ready t fun t =>
      match Total.number t with
      | some value => .inl (.number value)
      | none =>
        match Total.find s.sums t with
        | some z => .inl (.row z)
        | none => s.byMix op x y a b (some t)
  | none =>
    match Sat.short op x y (a.bind Total.number) (b.bind Total.number) with
    | some out => .inl out
    | none => s.byMix op x y a b none

/-- How large the number in row `x` can be, as far as it is known without its total. -/
def State.spanAt (s : State) (x : Nat) : Span :=
  match (s.results.get x).findSome? fun
    | .span z f => bif z.beq x then some f else none
    | .byte z => bif z.beq x then some (.ofRow x 255) else none
    | _ => none with
  | some f => f
  | none => .ofRow x 4294967295

/-- How large the number in row `x` can be. `a` is its total. -/
def State.spanOf (s : State) (x : Nat) (a : Option Nat) : Span :=
  match a.bind (Span.ofTotal s.spanAt) with
  | some f => f
  | none => s.spanAt x

/--
How large a difference or the result of a shift to the right can be. Row `x` has the first number, `a` is its total, `b`
is the second number, where it is known, and `total` is the total of the result.
-/
def State.spanned (s : State) (op : Op) (x : Nat) (a : Option Nat) (b : Option Word) (total : Option Nat) :
    Option Span :=
  match op with
  | .sub => total.bind (Span.ofTotal s.spanAt)
  | .srl => b.bind fun b => ((s.spanOf x a).shift (b.toNat % 32)).ready fun f =>
    bif f.parts.ble 18446744073709551616 then some f else none
  | _ => none

/-- The bits that are zero in a number of at most 31 bits with these limits. It goes into row `z`. -/
def highBits (z : Nat) : Option Span → List Known
  | some f => ready f.top fun top =>
    bif top.blt 2147483648 then [.within z (.ofNat 32 (2 ^ (top.log2 + 1) - 1))] else []
  | none => []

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

/-- The table, where `t` is the mix of the number in row `z`, if there is one. -/
def learnMix (results : Index Result) (z : Nat) : Option Nat → Index Result
  | some t => (results.add (.mix z t) z).add (.mix z t) (Mix.key t)
  | none => results

/-- The table, where the number in row `z` is within these limits, if there are any. -/
def learnSpan (results : Index Result) (z : Nat) : Option Span → Index Result
  | some f => results.add (.span z f) z
  | none => results

/--
Register `rd` gets the result of an operation on the numbers in rows `x` and `y`: the row where it is, if it was
calculated before, and otherwise row `z`. `forms` has its total, if it is a sum that is in no row, and its mix. `span` says
how large it can be.
-/
def State.calculate (s : State) (op : Op) (rd : Reg) (x y : Nat) (forms : Forms) (span : Option Span)
    (z next : Nat) (new : Option (List Family × List Known)) : Option State :=
  match forms.total with
  | some t =>
    s.fresh rd z next (learnMix s.results z forms.mix) (Total.learn s.sums z t)
      (new.map fun (fs, ks) => (fs, highBits z span ++ ks))
  | none =>
    match s.calculated op x y with
    | some z => some { s with row := setRow s.row rd z, next }
    | none =>
      s.fresh rd z next (learnSpan (learnMix (s.results.add (.operation op x y z) (x + y)) z forms.mix) z span) s.sums
        new

/--
Register `rd` gets the result of an operation on the number in row `x` and on `value`. This number is for row `fresh`,
if it is in none yet, and the result is for the rows from `z` on. `next` is the number of rows from then on.
-/
def State.withNumber (s : State) (op : Op) (rd : Reg) (x : Nat) (value : Word) (fresh z next : Nat) : Option State :=
  let a := Total.ofRow s.sums x
  match s.short op x fresh a (some value.toNat) with
  | .inl out => some (s.take rd z next out)
  | .inr forms =>
    let span := s.spanned op x a (some value) forms.total
    match s.holding value with
    | some y => s.calculate op rd x y forms span z next (immFamilies op x y z value)
    | none => (s.knowing fresh value).calculate op rd x fresh forms span z next (immFamilies op x fresh z value)

/-- The operation, the row of its first number and the second number that are simpler than `op`, and the row for it. -/
def easier (op : Op) (x y z : Nat) (a b : Option Word) : Option (Op × Nat × Word × Nat) :=
  match b with
  | some b => (simpler op b).map fun (op', v) => (op', x, v, z + 1)
  | none =>
    match op with
    | .mul => a.bind fun a => (simpler .mul a).map fun (op', v) => (op', y, v, z + 2)
    | _ => none

def step (s : State) : Instr → Option State
  | .reg op rd rs1 rs2 =>
    let x := s.row rs1.toNat
    let y := s.row rs2.toNat
    let a := Total.ofRow s.sums x
    let b := Total.ofRow s.sums y
    let next := s.next + opSize op
    match easier op x y s.next (a.bind Total.number) (b.bind Total.number) with
    | some (op', x', value, fresh) => s.withNumber op' rd x' value fresh s.next next
    | none =>
      match s.short op x y a b with
      | .inl out => some (s.take rd s.next next out)
      | .inr forms =>
        s.calculate op rd x y forms (s.spanned op x a (b.bind Total.number) forms.total) s.next next
          (regFamilies op x y s.next (a.bind Total.number) (b.bind Total.number))
  | .imm op rd rs1 value =>
    s.withNumber op rd (s.row rs1.toNat) value s.next (s.next + 1) (s.next + (immSize op + 1))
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
  obtain ⟨d, hd, h⟩ := List.exists_of_findSome?_eq_some h
  have holds := fits.results d (Index.mem_of_mem_get hd)
  cases d with
  | mix | byte | span => cases h
  | operation op' x' y' z' =>
    cases same : decide (Matches op' x' y' op x y) <;> simp only [same] at h <;> cases h
    exact holds.trans ((of_decide_eq_true same).holds rows)

theorem number_of_total {rows : Nat → Word} {z : Nat} {c : Option Nat}
    (hc : ∀ t, c = some t → rows z = Total.value rows t) (v : Word) (hv : c.bind Total.number = some v) :
    rows z = v := by
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.1 hv
  exact (hc t ht).trans (Total.number_holds hv)

theorem State.Fits.mixOf {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {x : Nat}
    {a : Option Nat} (ha : ∀ t, a = some t → rows x = Total.value rows t) {t : Nat} (h : s.mixOf x a = some t) :
    Mix.Of rows t (rows x) := by
  unfold State.mixOf at h
  split at h
  · rename_i value hv
    cases h
    rw [number_of_total ha value hv]
    exact Mix.of_number value
  · split at h
    · rename_i u hu
      cases h
      obtain ⟨d, hd, h⟩ := List.exists_of_findSome?_eq_some hu
      have holds := fits.results d (Index.mem_of_mem_get hd)
      cases d with
      | operation | span => cases h
      | mix z u =>
        cases same : z.beq x <;> simp only [same] at h <;> cases h
        exact Nat.eq_of_beq_eq_true same ▸ holds
      | byte z =>
        cases same : z.beq x && x.blt Mix.limit <;> simp only [same] at h <;> cases h
        have ⟨same, less⟩ := Bool.and_eq_true_iff.1 same
        cases Nat.eq_of_beq_eq_true same
        exact Mix.of_byte (by simpa using less) holds
    · cases less : x.blt Mix.limit <;> rw [less] at h <;> cases h
      exact Mix.of_single (by simpa using less)

theorem State.Fits.mixed {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {t z : Nat} {v : Word}
    (h : s.mixed t = some z) (hv : Mix.Of rows t v) : rows z = v := by
  unfold State.mixed at h
  split at h
  · rename_i z hz
    cases h
    obtain ⟨d, hd, h⟩ := List.exists_of_findSome?_eq_some hz
    have holds := fits.results d (Index.mem_of_mem_get hd)
    cases d with
    | operation | byte | span => cases h
    | mix z u =>
      cases same : u.beq t <;> simp only [same] at h <;> cases h
      cases Nat.eq_of_beq_eq_true same
      exact holds.unique hv
  · split at h
    · rename_i z hz
      cases h
      exact Mix.alone_holds hz hv
    · rw [ready_eq] at h
      generalize Mix.lastRow t = x at h
      obtain ⟨d, hd, h⟩ := List.exists_of_findSome?_eq_some h
      have holds := fits.results d (Index.mem_of_mem_get hd)
      cases d with
      | operation | mix | span => cases h
      | byte y =>
        cases same : x.blt Mix.limit && t.beq (Mix.lowByte x) && y.beq x <;> simp only [same] at h <;> cases h
        simp only [Bool.and_eq_true, Nat.blt_eq] at same
        obtain ⟨⟨less, form⟩, same⟩ := same
        cases Nat.eq_of_beq_eq_true same
        cases Nat.eq_of_beq_eq_true form
        exact (Mix.of_byte less holds).unique hv

/-- What is remembered about the number `v` is true. -/
structure Forms.Holds (forms : Forms) (rows : Nat → Word) (v : Word) : Prop where
  total : ∀ t, forms.total = some t → v = Total.value rows t
  mix : ∀ t, forms.mix = some t → Mix.Of rows t v

theorem State.Fits.byMix {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {x y : Nat} {a b total : Option Nat} (ha : ∀ t, a = some t → rows x = Total.value rows t)
    (hb : ∀ t, b = some t → rows y = Total.value rows t)
    (sum : ∀ t, total = some t → op.eval (rows x) (rows y) = Total.value rows t) :
    (s.byMix op x y a b total).elim (·.Holds rows (op.eval (rows x) (rows y)))
      (·.Holds rows (op.eval (rows x) (rows y))) := by
  unfold State.byMix
  split
  · rename_i t ht
    have mix := Mix.result_holds ht (fun _ => fits.mixOf ha) (fun _ => fits.mixOf hb) (number_of_total ha)
      (number_of_total hb)
    rw [ready_eq]
    split
    · rename_i value hv
      exact (Mix.number_holds hv mix).symm
    · split
      · rename_i z hz
        exact fits.mixed hz mix
      · exact ⟨sum, fun _ h => Option.some.inj h ▸ mix⟩
  · exact ⟨sum, nofun⟩

theorem State.Fits.short {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {x y : Nat} {a b : Option Nat} (ha : ∀ t, a = some t → rows x = Total.value rows t)
    (hb : ∀ t, b = some t → rows y = Total.value rows t) :
    (s.short op x y a b).elim (·.Holds rows (op.eval (rows x) (rows y)))
      (·.Holds rows (op.eval (rows x) (rows y))) := by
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
      · exact fits.byMix ha hb fun _ h => Option.some.inj h ▸ sum
  · split
    · rename_i out ho
      exact short_holds ho (number_of_total ha) (number_of_total hb)
    · exact fits.byMix ha hb nofun

theorem State.Fits.spanAt {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) (x : Nat) :
    (s.spanAt x).Holds rows (rows x).toNat := by
  unfold State.spanAt
  split
  · rename_i f hf
    obtain ⟨d, hd, h⟩ := List.exists_of_findSome?_eq_some hf
    have holds := fits.results d (Index.mem_of_mem_get hd)
    cases d with
    | operation | mix => cases h
    | span z g =>
      cases same : z.beq x <;> simp only [same] at h <;> cases h
      exact Nat.eq_of_beq_eq_true same ▸ holds
    | byte z =>
      cases same : z.beq x <;> simp only [same] at h <;> cases h
      cases Nat.eq_of_beq_eq_true same
      refine Span.ofRow_holds ?_
      rw [← show rows x &&& 255#32 = rows x from holds, BitVec.toNat_and]
      exact Nat.and_le_right
  · exact Span.ofRow_holds (by have := (rows x).isLt; omega)

theorem State.Fits.spanOf {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {x : Nat}
    {a : Option Nat} (ha : ∀ t, a = some t → rows x = Total.value rows t) :
    (s.spanOf x a).Holds rows (rows x).toNat := by
  unfold State.spanOf
  split
  · rename_i f hf
    obtain ⟨t, ht, hf⟩ := Option.bind_eq_some_iff.1 hf
    exact ha t ht ▸ Span.ofTotal_holds fits.spanAt hf
  · exact fits.spanAt x

theorem State.Fits.spanned {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op} {x y : Nat}
    {a total : Option Nat} {b : Option Word} (ha : ∀ t, a = some t → rows x = Total.value rows t)
    (hb : ∀ v, b = some v → rows y = v)
    (sum : ∀ t, total = some t → op.eval (rows x) (rows y) = Total.value rows t) :
    ∀ f, s.spanned op x a b total = some f → f.Holds rows (op.eval (rows x) (rows y)).toNat := by
  intro f h
  unfold State.spanned at h
  split at h
  · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    exact sum t ht ▸ Span.ofTotal_holds fits.spanAt h
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Span.ready_eq] at h
    generalize hg : (s.spanOf x a).shift (v.toNat % 32) = g at h
    cases few : g.parts.ble 18446744073709551616 <;> rw [few] at h <;> cases h
    subst hg
    rw [hb v hv]
    have amount : (v &&& 31#32).toNat = v.toNat % 32 := by
      rw [BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod v.toNat 5
    have same : (Op.eval .srl (rows x) v).toNat = (rows x).toNat / 2 ^ (v.toNat % 32) := by
      show ((rows x) >>> (v &&& 31#32).toNat).toNat = _
      rw [amount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact same ▸ (fits.spanOf ha).shift _
  · cases h

theorem highBits_hold {rows : Nat → Word} {z : Nat} {span : Option Span}
    (h : ∀ f, span = some f → f.Holds rows (rows z).toNat) : ∀ k ∈ highBits z span, k.Holds rows := by
  cases span with
  | none => exact fun _ hk => nomatch hk
  | some f =>
    have le := (h f rfl).le_top
    simp only [highBits, ready_eq]
    generalize f.top = top at le
    cases top.blt 2147483648 with
    | false => exact fun _ hk => nomatch hk
    | true =>
      intro k hk
      cases List.mem_singleton.1 hk
      refine Known.within_holds fun i hi => ?_
      have less : (rows z).toNat < 2 ^ (top.log2 + 1) := Nat.lt_of_le_of_lt le Nat.lt_log2_self
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true (BitVec.lt_of_getLsbD hi)]
      refine decide_eq_true (Decidable.byContradiction fun high => ?_)
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le less (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 high)))
      exact Bool.false_ne_true (zero.symm.trans hi)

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

theorem learnMix_holds {results : Index Result} {rows : Nat → Word} (h : ∀ d ∈ results, d.Holds rows) {z : Nat}
    {mix : Option Nat} (new : ∀ t, mix = some t → Mix.Of rows t (rows z)) :
    ∀ d ∈ learnMix results z mix, d.Holds rows := by
  cases mix with
  | none => exact h
  | some t =>
    intro d hd
    rcases Index.mem_add hd with rfl | hd
    · exact new t rfl
    · rcases Index.mem_add hd with rfl | hd
      · exact new t rfl
      · exact h d hd

theorem learnSpan_holds {results : Index Result} {rows : Nat → Word} (h : ∀ d ∈ results, d.Holds rows) {z : Nat}
    {span : Option Span} (new : ∀ f, span = some f → f.Holds rows (rows z).toNat) :
    ∀ d ∈ learnSpan results z span, d.Holds rows := by
  cases span with
  | none => exact h
  | some f => exact fun d hd => (Index.mem_add hd).elim (fun e => e ▸ new f rfl) (h d)

theorem State.Fits.calculate {s s' : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {rd : Reg} {x y z next : Nat} {forms : Forms} {span : Option Span}
    {new : Option (List Family × List Known)} (h : s.calculate op rd x y forms span z next new = some s')
    (remember : forms.Holds rows (op.eval (rows x) (rows y)))
    (small : ∀ f, span = some f → f.Holds rows (op.eval (rows x) (rows y)).toNat)
    (hz : rows z = op.eval (rows x) (rows y)) (hold : Hold rows new) :
    s'.Fits rows (write r rd (op.eval (rows x) (rows y))) ∧ s'.next = next := by
  have mix {results : Index Result} (hr : ∀ d ∈ results, d.Holds rows) :
      ∀ d ∈ learnMix results z forms.mix, d.Holds rows := learnMix_holds hr fun t ht => hz ▸ remember.mix t ht
  have small f (hf : span = some f) : f.Holds rows (rows z).toNat := hz ▸ small f hf
  unfold State.calculate at h
  split at h
  · rename_i t ht
    refine fits.fresh h hz ?_ (mix fits.results) (Total.learn_holds fits.sums (hz.trans (remember.total t ht)))
    intro fs ks both
    obtain ⟨⟨fs', ks'⟩, h, both⟩ := Option.map_eq_some_iff.1 both
    cases both
    have ⟨h1, h2⟩ := hold _ _ h
    exact ⟨h1, fun k hk => (List.mem_append.1 hk).elim (highBits_hold small k) (h2 k)⟩
  · split at h
    · rename_i z hz
      cases h
      exact ⟨⟨setRow_fits fits.row (fits.calculated hz), fits.families, fits.known, fits.results, fits.sums⟩, rfl⟩
    · have holds : ∀ d ∈ s.results.add (.operation op x y z) (x + y), d.Holds rows :=
        fun d hd => (Index.mem_add hd).elim (fun e => e ▸ hz) (fits.results d)
      exact fits.fresh h hz hold (learnSpan_holds (mix holds) small) fits.sums

theorem State.Fits.withNumber {s s' : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {op : Op}
    {rd : Reg} {x fresh z next : Nat} {value : Word} (h : s.withNumber op rd x value fresh z next = some s')
    (hv : rows fresh = value) (new : ∀ j < immSize op, rows (z + j) = (immRows op (rows x) value).getD j 0#32) :
    s'.Fits rows (write r rd (op.eval (rows x) value)) ∧ s'.next = next := by
  have hz : rows z = op.eval (rows x) value := (new 0 (by cases op <;> decide)).trans (by cases op <;> rfl)
  have ho := fits.short (op := op) (x := x) (y := fresh) (b := some value.toNat) (fun _ => Total.ofRow_holds fits.sums)
    fun _ h => Option.some.inj h ▸ hv.trans (Total.value_toNat value).symm
  rw [hv] at ho
  simp only [State.withNumber] at h
  split at h
  · rename_i out he
    cases h
    rw [he] at ho
    exact fits.take hz ho
  rename_i forms he
  rw [he] at ho
  have small := fits.spanned (op := op) (x := x) (y := fresh) (b := some value) (total := forms.total)
    (fun _ => Total.ofRow_holds fits.sums) (fun _ e => Option.some.inj e ▸ hv) (hv.symm ▸ ho.total)
  rw [hv] at small
  split at h
  · rename_i y hy
    have hy := fits.holding hy
    have := fits.calculate h (hy.symm ▸ ho) (hy.symm ▸ small) (hy.symm ▸ hz) fun _ _ hf => immFamilies_hold hf hy new
    rwa [hy] at this
  · have := (fits.knowing hv).calculate h (hv.symm ▸ ho) (hv.symm ▸ small) (hv.symm ▸ hz)
      fun _ _ hf => immFamilies_hold hf hv new
    rwa [hv] at this

/-- The simpler operation gives the same, and its number is in the row that `easier` says. -/
theorem easier_holds {op op' : Op} {x y z x' fresh : Nat} {a b : Option Word} {value : Word} {rows : Nat → Word}
    (h : easier op x y z a b = some (op', x', value, fresh)) (ha : ∀ v, a = some v → rows x = v)
    (hb : ∀ v, b = some v → rows y = v)
    (new : ∀ j < opSize op, rows (z + j) = (opRows op (rows x) (rows y)).getD j 0#32) :
    op.eval (rows x) (rows y) = op'.eval (rows x') value ∧ rows fresh = value ∧ immSize op' = 1 := by
  have one {op : Op} {v : Word} (h : simpler op v = some (op', value)) : immSize op' = 1 := by
    cases op <;> try cases h
    all_goals
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      rfl
  unfold easier at h
  split at h
  · rename_i v
    obtain ⟨⟨o, w⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have hv := hb v rfl
    have there : simplerNumber op (rows y) = value := by rw [simplerNumber, hv, hs]; rfl
    refine ⟨hv ▸ simpler_eq hs _, ?_, one hs⟩
    cases op <;> try cases hs
    all_goals exact (new 1 (by decide)).trans there
  · split at h
    · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨o, w⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have hv := ha v hv
      have there : simplerNumber .mul (rows x) = value := by rw [simplerNumber, hv, hs]; rfl
      exact ⟨(eval_swap rfl _ _).trans (hv ▸ simpler_eq hs _), (new 2 (by decide)).trans there, one hs⟩
    · cases h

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
    · rename_i op' x' value fresh he
      obtain ⟨same, hv, one⟩ := easier_holds he (number_of_total fun _ => Total.ofRow_holds fits.sums)
        (number_of_total fun _ => Total.ofRow_holds fits.sums) new
      rw [same]
      refine fits.withNumber h hv fun j hj => ?_
      have first := (new 0 (by cases op <;> decide)).trans same
      rw [one] at hj
      cases Nat.lt_one_iff.1 hj
      exact first.trans (by cases op' <;> rfl)
    split at h
    · rename_i out he
      cases h
      rw [he] at ho
      exact fits.take (new 0 (by cases op <;> decide)) ho
    · rename_i forms he
      rw [he] at ho
      have small := fits.spanned (op := op) (x := s.row rs1.toNat) (y := s.row rs2.toNat) (total := forms.total)
        (fun _ => Total.ofRow_holds fits.sums) (number_of_total fun _ => Total.ofRow_holds fits.sums) ho.total
      exact fits.calculate h ho small (new 0 (by cases op <;> decide)) fun _ _ hf =>
        regFamilies_hold hf (number_of_total fun _ => Total.ofRow_holds fits.sums)
          (number_of_total fun _ => Total.ofRow_holds fits.sums) new
  | imm op rd rs1 value =>
    simp only [step] at h
    simp only [newRows, List.length_cons, length_immRows] at new ⊢
    simp only [exec, ← fits.row rs1] at new ⊢
    refine fits.withNumber h (new 0 (by omega)) fun j hj => ?_
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact new (j + 1) (by omega)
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

theorem State.calculate_behind {s s' : State} {op : Op} {rd : Reg} {x y : Nat} {forms : Forms}
    {span : Option Span} {z next k : Nat} {new : Option (List Family × List Known)}
    (h : s.calculate op rd x y forms span z next new = some s')
    (hk : 32 ≤ k) :
    s'.row k = s.row k := by
  unfold State.calculate at h
  split at h
  · exact State.fresh_behind h hk
  · split at h
    · cases h
      exact setRow_behind _ _ _ hk
    · exact State.fresh_behind h hk

theorem State.withNumber_behind {s s' : State} {op : Op} {rd : Reg} {x fresh z next k : Nat} {value : Word}
    (h : s.withNumber op rd x value fresh z next = some s') (hk : 32 ≤ k) : s'.row k = s.row k := by
  simp only [State.withNumber] at h
  split at h
  · cases h
    exact s.take_behind _ _ _ _ hk
  split at h
  · exact State.calculate_behind h hk
  · exact State.calculate_behind (s := s.knowing fresh value) h hk

theorem step_behind {s s' : State} {i : Instr} (h : step s i = some s') {k : Nat} (hk : 32 ≤ k) :
    s'.row k = s.row k := by
  cases i with
  | reg op rd rs1 rs2 =>
    simp only [step] at h
    split at h
    · exact State.withNumber_behind h hk
    split at h
    · cases h
      exact s.take_behind _ _ _ _ hk
    · exact State.calculate_behind h hk
  | imm op rd rs1 value => exact State.withNumber_behind h hk
  | lui rd value =>
    cases h
    exact s.take_behind _ _ _ _ hk
  | branch _ _ _ _ => cases h
  | jump _ => cases h
  | load _ _ _ _ => cases h
  | store _ _ _ _ => cases h
  | ret => cases h

end Matchmark.Prove.Sat
