/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Run
import Matchmark.Prove.Sat.Paths

/-!
# From a computed answer to a proof about a claim

`problem` follows both pieces of code on unknown inputs. It gives every number a row and collects the
clauses about their bits. One more clause says that some compared register ends up different, or that a
side has not returned yet. If resolution shows that these clauses contradict each other, the two pieces
of code do the same.

How far to follow each side, and when to give a loop up, is said by a plan for each of them. With a plan that
gives up too early the clauses do not contradict each other, because a run may still be in the loop. The cells
of memory that the two sides use are a list, the same one for both. Without a cell that a load or store needs
there is no problem at all, and so no proof.

`equivalent_of_derived` is the theorem behind this. A proof about a claim is then nothing but this
theorem and the resolution steps that end with an empty clause.

How the results are compared at the end does not depend on the processor: `compare` adds the clauses for
it, and `compare_same` says what a contradiction means. `ArmCheck` uses both as well, and follows the RISC-V images
of Arm code with `side_fits`.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The clauses, and the bits that are known, for a claim. They contradict each other if it holds. -/
structure Problem where
  families : List Family
  known : List Known

/-- Rows used to express the limits on the initial registers. -/
def conditionRows : List Cond → Regs → List Word
  | [], _ => []
  | .eq _ _ :: rest, r => conditionRows rest r
  | .multipleOf .. :: rest, r | .signed .. :: rest, r | .apart .. :: rest, r => conditionRows rest r
  | .below reg value :: rest, r =>
    value :: opRows .sltu (read r reg) value ++ conditionRows rest r

/--
The clauses for a signed range of `bits` bits about the number in row `x`: every bit from `bits` on equals the bit
before it, which is the sign. There are two clauses for each, one for either value of the sign.
-/
def signFamilies (x bits : Nat) : List Family :=
  [{ count := 32 - bits, fixed := [⟨x, bits - 1, false⟩], moving := [⟨x, bits, true⟩] },
   { count := 32 - bits, fixed := [⟨x, bits - 1, true⟩], moving := [⟨x, bits, false⟩] }]

/-- In a signed range, all bits from the sign on equal the highest one. -/
theorem above_sign {x : Word} {bits j : Nat} (low : -(2 ^ (bits - 1) : Int) ≤ x.toInt)
    (high : x.toInt < 2 ^ (bits - 1)) (from_ : bits - 1 ≤ j) (below : j < 32) : x.getLsbD j = x.msb := by
  have large : 2 ^ (bits - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) from_
  have cast : (2 ^ (bits - 1) : Int) = ((2 ^ (bits - 1) : Nat) : Int) := by simp
  rw [cast] at low high
  rw [BitVec.toInt_eq_msb_cond] at low high
  cases sign : x.msb <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] at low high
  · rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) large)]
  · have complement : (~~~x).getLsbD j = false := by
      have := x.isLt
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
      rw [BitVec.toNat_not]
      omega
    simpa [BitVec.getLsbD_not, below] using complement

theorem signFamilies_hold {rows : Nat → Word} {x bits : Nat}
    (range : -(2 ^ (bits - 1) : Int) ≤ (rows x).toInt ∧ (rows x).toInt < 2 ^ (bits - 1)) :
    ∀ f ∈ signFamilies x bits, f.Holds rows := by
  intro f hf i hi
  have count : f.count = 32 - bits := by
    rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · cases List.mem_singleton.1 hf
      rfl
  have first : bits - 1 < 32 := by omega
  have moved : bits + i < 32 := by omega
  have same : (rows x).getLsbD (bits + i) = (rows x).getLsbD (bits - 1) :=
    (above_sign range.1 range.2 (by omega) moved).trans (above_sign range.1 range.2 (Nat.le_refl _) first).symm
  rcases List.mem_cons.1 hf with rfl | hf
  · cases sign : (rows x).getLsbD (bits - 1)
    · exact .inl ⟨_, .head _, by simpa using first, by simpa using sign⟩
    · exact .inr ⟨_, .head _, moved, same.trans sign⟩
  · cases List.mem_singleton.1 hf
    cases sign : (rows x).getLsbD (bits - 1)
    · exact .inr ⟨_, .head _, moved, same.trans sign⟩
    · exact .inl ⟨_, .head _, by simpa using first, by simpa using sign⟩

/-- Add the clauses for the conditions to the initial state. -/
def conditions : List Cond → State → State
  | [], s => s
  -- the solver does not learn which parts of memory are apart
  | .apart .. :: rest, s => conditions rest s
  | .signed reg bits :: rest, s =>
    conditions rest { s with families := signFamilies (s.row reg.toNat) bits ++ s.families }
  | .multipleOf reg n :: rest, s =>
    conditions rest { s with known := .multiple (s.row reg.toNat) n :: s.known }
  | .eq reg value :: rest, s =>
    conditions rest (s.knowing (s.row reg.toNat) value)
  | .below reg value :: rest, s =>
    let z := s.next + 1
    let (fs, ks) := (opFamilies .sltu (s.row reg.toNat) s.next z).getD ([], [])
    conditions rest { s with
      next := s.next + 4
      families := fs ++ s.families
      known := .value s.next value :: .value z 1#32 :: ks ++ s.known }

/-- What is known about these rows: each holds its number. -/
def knowingAll (s : State) : List (Nat × Word) → State
  | [] => s
  | (z, value) :: rest => knowingAll (s.knowing z value) rest

/-- These rows have numbers below 256. -/
def smallRows : List Nat → Index Result
  | [] => .empty
  | z :: rest => (smallRows rest).add (.byte z) z

/-- The rows of the registers and cells, before the conditions. -/
abbrev rowsOf (width : Nat) (bytes : List Nat) : State :=
  { row := .of (List.range width), next := width, families := []
    known := .value 0 0#32 :: bytes.map (.within · 255#32)
    results := smallRows bytes, sums := Total.learn .empty 0 0 }

/--
The start: the first `width` rows are the 32 registers and the cells of memory, each in the row with its own
number. `x0` is zero, the rows `bytes` have numbers below 256, and the rows `constants` hold the numbers that the claim
gives, like the numbers in the code.
-/
def start (width : Nat) (assume : List Cond) (bytes : List Nat := []) (constants : List (Nat × Word) := []) : State :=
  knowingAll (conditions assume (rowsOf width bytes)) constants

/-- The rows of those cells that are a single byte. The first of the cells is in row `z`. -/
def byteRows : (z : Nat) → List Cell → List Nat
  | _, [] => []
  | z, cell :: rest => bif cell.word then byteRows (z + 1) rest else z :: byteRows (z + 1) rest

/-- The lowest byte of each of these rows is what the row holds. -/
def ownBytes : List Nat → Index Fact → Index Fact
  | [], facts => facts
  | z :: rest, facts => (facts.add (.byte z 0 z) z).ready (ownBytes rest)

/-- How to follow one side. -/
structure Plan where
  /-- the numbers of steps for `Paths.along` -/
  steps : List Nat
  /-- when each instruction has its turn, or nothing if that is in the order of the indices -/
  turns : List Nat := []
  /-- the parts of the code in which places with different numbers in a register stay apart, if there are `turns` -/
  apart : List Apart := []
  /-- the instructions behind which a place becomes two, for the results 0 and 1, if there are `turns` -/
  split : List Nat := []
  /-- the tables from which a load or store takes the number that its address names -/
  tables : List Table := []
  deriving DecidableEq, Repr

/-- The order in which the open places go on. -/
def Plan.order (plan : Plan) : Option Order :=
  match plan.turns with
  | [] => none
  | turns => some ⟨.ofList 8 turns, plan.apart, plan.split⟩

/-- Follows one side by a plan, from the rows of `t`. -/
def side (code : List Encoded) (layout : Layout) (plan : Plan) (t : State) (facts : Index Fact) :
    Option Paths :=
  match Paths.start code t facts with
  | none => none
  | some s => s.along code (lines code) { layout with tables := plan.tables } plan.order plan.steps

/-- The place behind the last instruction, and all others, from which the code still has to go on. -/
def Paths.ended (code : List Encoded) (s : Paths) : Option (Place × List Place) :=
  match s.places.filter (·.index == code.length) with
  | [p] => some (p, s.places.filter (·.index != code.length))
  | _ => none

/--
The places, below `width`, that have to be compared bit by bit, because they count and end up in different
rows, `a` on one side and `b` on the other.
-/
def toCompare (width : Nat) (counts : Nat → Bool) (a b : Nat → Nat) : List Nat :=
  (List.range width).filter fun i => a i != b i && counts i

/-- Rows from `next` on hold the bits in which the compared places differ. -/
def diffFamilies (a b : Nat → Nat) (next : Nat) : List Nat → List Family
  | [] => []
  | i :: rest => xorFamilies (a i) (b i) next ++ diffFamilies a b (next + 1) rest

/-- One of the literals `others` is true, or some bit is set in the `count` rows from `next` on. -/
def goal (others : List Lit) (next count : Nat) : Family where
  count := 1
  fixed := others ++
    (List.range count).flatMap fun k => (List.range 32).map fun bit => ⟨next + k, bit, true⟩

/--
What contradicts itself if both sides end with the same. There are `width` places, and those that count are in
the rows `a` on one side and `b` on the other. `others` are literals that are true if a side has not returned.
The rest are the number of rows so far, the clauses about them, and what is known.
-/
def compare (width : Nat) (counts : Nat → Bool) (others : List Lit) (a b : Nat → Nat) (next : Nat)
    (families : List Family) (known : List Known) : Problem :=
  let places := toCompare width counts a b
  { families := goal others next places.length :: diffFamilies a b next places ++ families
    known }

/--
What counts: the registers that may not differ, and behind the 32 registers the cells that may not. The return
address `x1` always counts, as it is the place to which the code returns.
-/
def counts (c : Claim) (cells : List Cell) (i : Nat) : Bool :=
  if i < 32 then i == 1 || !c.mayDiffer.any fun reg => reg.toNat == i
  else
    match cells[i - 32]? with
    | some cell => !cell.scratch c
    | none => true

/-- The clauses for a claim, with these cells of memory and each side followed by its plan. -/
def problem (c : Claim) (cells : List Cell) (left right : Plan) : Option Problem :=
  let layout := layout c cells
  let bytes := byteRows 32 cells
  let s := start layout.width c.assume bytes (givenRows (givenBytes c) 32 cells)
  match side c.left layout left s (ownBytes bytes .empty) with
  | none => none
  | some a =>
    -- the right side starts with the same numbers, and may use what the left side calculated
    match side c.right layout right (a.state s.row) a.facts with
    | none => none
    | some b =>
      match a.ended c.left, b.ended c.right with
      | some (p, lefts), some (q, rights) =>
        some (compare layout.width (counts c cells) ((lefts ++ rights).map (·.guard)) p.row q.row
          b.next b.families b.known)
      | _, _ => none

/--
The clauses of a problem, by family and number. There is room for `2 ^ room` families. Without a
problem, every clause is one that always holds.
-/
noncomputable def clauses (p : Option Problem) (room : Nat) : Nat → Nat → Nat :=
  (p.rec (.leaf 0 0 0) fun p => Families.ofList room 0 p.families : Families).clause

/-- The literals of a problem that are known to be false. -/
noncomputable def knownFalse (p : Option Problem) : Nat :=
  p.rec 0 fun p => Known.allFalseLits p.known

/-- If the empty clause follows from a problem, then no rows are as it says. -/
theorem contradiction_of_derived {p : Option Problem} {room : Nat}
    (last : Derived (clauses p room) (knownFalse p)) (h : Nat.beq last.clause 0 = true) :
    ∃ q, p = some q ∧
      ∀ rows, (∀ f ∈ q.families, f.Holds rows) → (∀ k ∈ q.known, k.Holds rows) → False := by
  obtain ⟨clause, follows⟩ := last
  have empty : clause = 0 := Nat.eq_of_beq_eq_true h
  subst empty
  cases p with
  | none =>
    exact absurd (follows (bits fun _ => 0#32) (fun _ _ => holds_always _)
      fun k hk => by simp [knownFalse] at hk) not_holds_zero
  | some q =>
    exact ⟨q, rfl, fun rows families known => not_holds_zero <|
      follows (bits rows) (Families.holds_ofList room 0 families) (Known.allFalse known)⟩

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
      · have hv : rows (s.row reg.toNat) = value := (fits.row reg).trans (hr _ (.head _))
        exact fits.knowing hv
      · exact fun c hc => hr c (.tail _ hc)
      · exact new
    | multipleOf reg n =>
      simp only [conditions, conditionRows]
      apply ih
      · refine ⟨fits.row, fits.families, fun k hk => ?_, fits.results, fits.sums⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact Known.multiple_holds (by rw [fits.row reg]; exact hr _ (.head _))
        · exact fits.known k hk
      · exact fun c hc => hr c (.tail _ hc)
      · exact new
    | signed reg bits =>
      simp only [conditions, conditionRows]
      apply ih
      · refine ⟨fits.row, fun f hf => ?_, fits.known, fits.results, fits.sums⟩
        rcases List.mem_append.1 hf with hf | hf
        · exact signFamilies_hold (by rw [fits.row reg]; exact hr _ (.head _)) f hf
        · exact fits.families f hf
      · exact fun c hc => hr c (.tail _ hc)
      · exact new
    | apart _ _ =>
      simp only [conditions, conditionRows]
      exact ih fits (fun c hc => hr c (.tail _ hc)) new
    | below reg value =>
      have hv : rows s.next = value := new 0 (by simp [conditionRows])
      have hn : ∀ j < opSize .sltu,
          rows (s.next + 1 + j) = (opRows .sltu (rows (s.row reg.toNat)) (rows s.next)).getD j 0#32 := by
        intro j hj
        have hj : j < 3 := by simpa [opSize] using hj
        rw [fits.row, hv]
        have h := new (j + 1) (by
          simp only [conditionRows, List.length_cons, List.length_append, length_opRows, opSize] <;> omega)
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
          refine ⟨fits.row, ?_, ?_, fits.results, fits.sums⟩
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
          have h := new (4 + j) (by
            simp only [conditionRows, List.length_cons, List.length_append, length_opRows, opSize] <;> omega)
          simp only [conditionRows, List.getD] at h
          rw [List.getElem?_append_right (by simp [length_opRows, opSize])] at h
          simpa [List.getD, length_opRows, opSize, Nat.add_assoc] using h)
      simp only [opFamilies, Option.getD_some] at result ⊢
      refine ⟨result.1, ?_⟩
      simp only [List.length_append, List.length_cons, length_opRows, opSize]
      omega

theorem knowingAll_row (s : State) (given : List (Nat × Word)) : (knowingAll s given).row = s.row := by
  induction given generalizing s with
  | nil => rfl
  | cons first rest ih => exact (ih _).trans rfl

theorem knowingAll_next (s : State) (given : List (Nat × Word)) : (knowingAll s given).next = s.next := by
  induction given generalizing s with
  | nil => rfl
  | cons first rest ih => exact (ih _).trans rfl

theorem State.Fits.knowingAll {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r)
    {given : List (Nat × Word)} (h : ∀ g ∈ given, rows g.1 = g.2) : (Sat.knowingAll s given).Fits rows r := by
  induction given generalizing s with
  | nil => exact fits
  | cons first rest ih =>
    exact ih (fits.knowing (h first (.head _))) fun g hg => h g (.tail _ hg)

/-- The conditions are about the numbers at the start, and leave them where they are. -/
theorem conditions_row (assume : List Cond) (s : State) : (conditions assume s).row = s.row := by
  induction assume generalizing s with
  | nil => rfl
  | cons cond rest ih => cases cond <;> simp only [conditions] <;> exact ih _

theorem start_row {width : Nat} {assume : List Cond} {bytes : List Nat} {given : List (Nat × Word)} {i : Nat}
    (hi : i < width) : (start width assume bytes given).row i = i := by
  rw [start, knowingAll_row, conditions_row, rowsOf, Rows.of_apply]
  simp [List.getD, hi]

theorem smallRows_holds {rows : Nat → Word} {bytes : List Nat} (h : ∀ z ∈ bytes, rows z &&& 255#32 = rows z) :
    ∀ d ∈ smallRows bytes, d.Holds rows := by
  induction bytes with
  | nil => simp [smallRows]
  | cons z rest ih =>
    intro d hd
    rcases Index.mem_add hd with rfl | hd
    · exact h z (.head _)
    · exact ih (fun z hz => h z (.tail _ hz)) d hd

/--
The numbers in the rows at the start: what each place holds, first of all the registers, and what the conditions
need.
-/
theorem start_rows {width : Nat} {assume : List Cond} {bytes : List Nat} {given : List (Nat × Word)} {r : Regs}
    {holds : Nat → Word} (hr : ∀ cond ∈ assume, cond.Holds r) (hw : 32 ≤ width)
    (regs : ∀ i : Reg, holds i.toNat = read r i) (small : ∀ z ∈ bytes, z < width ∧ byteOf (holds z) 0 = holds z)
    (known : ∀ g ∈ given, g.1 < width ∧ holds g.1 = g.2) :
    ∃ vs, (start width assume bytes given).next = vs.length ∧ (∀ i < width, Puts vs i (holds i)) ∧
      ∀ rows, Starts vs rows → (start width assume bytes given).Fits rows r := by
  let first := (List.range width).map holds ++ conditionRows assume r
  have places (i : Nat) (hi : i < width) : Puts first i (holds i) := fun rows hrows => by
    rw [hrows.of_prefix (List.prefix_append ..) i (by simpa using hi)]
    simp [List.getD, hi]
  have began (rows : Nat → Word) (hrows : Starts first rows) :
      (start width assume bytes given).Fits rows r ∧
        (start width assume bytes given).next = width + (conditionRows assume r).length := by
    have row (i : Reg) : rows i.toNat = read r i :=
      (places i.toNat (Nat.lt_of_lt_of_le i.isLt hw) rows hrows).trans (regs i)
    have zero : rows 0 = Total.value rows 0 := (row 0#5).trans Total.value_zero.symm
    have inner := conditions_fits (s := rowsOf width bytes) (assume := assume) (r := r) (rows := rows)
      ⟨fun i => ?_, by simp, ?_, smallRows_holds fun z hz => ?_, Total.learn_holds (sums := .empty) (by simp) zero⟩ hr fun j hj => ?_
    · rw [start, knowingAll_next]
      exact ⟨inner.1.knowingAll fun g hg => (places g.1 (known g hg).1 rows hrows).trans (known g hg).2, inner.2⟩
    · have := Nat.lt_of_lt_of_le i.isLt hw
      simpa [Rows.of_apply, List.getD, this] using row i
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Known.value_holds (row 0#5)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk
        obtain ⟨short, own⟩ := small z hz
        refine Known.within_holds fun i hi => ?_
        rw [places z short rows hrows, ← own] at hi
        exact (Bool.and_eq_true_iff.1 ((BitVec.getLsbD_and ..).symm.trans hi)).2
    · obtain ⟨short, own⟩ := small z hz
      rw [places z short rows hrows, ← own]; simp [byteOf, BitVec.and_assoc]
    · simpa using hrows.behind hj
  refine ⟨first, ?_, places, fun rows hrows => (began rows hrows).1⟩
  rw [(began _ (starts_getD first)).2]
  simp [first]

theorem byteRows_mem {first z : Nat} {cells : List Cell} (h : z ∈ byteRows first cells) :
    ∃ j cell, cells[j]? = some cell ∧ cell.word = false ∧ z = first + j := by
  induction cells generalizing first with
  | nil => cases h
  | cons cell rest ih =>
    unfold byteRows at h
    cases word : cell.word with
    | true =>
      rw [word, Bool.cond_true] at h
      obtain ⟨j, other, hj, single, rfl⟩ := ih h
      exact ⟨j + 1, other, hj, single, Nat.add_right_comm ..⟩
    | false =>
      rw [word, Bool.cond_false] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨0, cell, rfl, word, rfl⟩
      · obtain ⟨j, other, hj, single, rfl⟩ := ih h
        exact ⟨j + 1, other, hj, single, Nat.add_right_comm ..⟩

theorem ownBytes_hold {vs : List Word} {bytes : List Nat} {facts : Index Fact}
    (own : ∀ z ∈ bytes, (Fact.byte z 0 z).Holds vs) (holds : ∀ d ∈ facts, d.Holds vs) :
    ∀ d ∈ ownBytes bytes facts, d.Holds vs := by
  induction bytes generalizing facts with
  | nil => exact holds
  | cons z rest ih =>
    rw [ownBytes, Index.ready_eq]
    refine ih (fun z hz => own z (List.mem_cons_of_mem _ hz)) fun d hd => ?_
    rcases Index.mem_add hd with rfl | hd
    · exact own z (List.mem_cons_self ..)
    · exact holds d hd

theorem side_fits {code : List Encoded} {parts : List Region} {cells : List (Word × Nat)} {layout : Layout}
    {start : RV32.State} {plan : Plan} {t : State} {facts : Index Fact} {s : Paths} {vs : List Word}
    (h : side code layout plan t facts = some s) (began : Began layout parts cells start vs)
    (next : t.next = vs.length) (fits : ∀ rows, Starts vs rows → t.Fits rows start.regs)
    (row : ∀ i < 32 + cells.length, Puts vs (t.row i) (held cells start i)) (holds : ∀ d ∈ facts, d.Holds vs) :
    ∃ vs', vs <+: vs' ∧ s.Fits vs' (.of code parts cells start) := by
  unfold side at h
  split at h
  · cases h
  · rename_i hs
    exact Paths.along_fits (layout := { layout with tables := plan.tables }) Course.of_follows
      (Paths.start_fits hs next fits row holds)
      ⟨began.row, began.layout.width, began.layout.slots⟩ h

/--
The place behind the last instruction has the registers and cells of some state in its rows. The code returns
in that state, or the run is still at one of the other places.
-/
theorem Paths.ended_fits {code : List Encoded} {parts : List Region} {cells : List (Word × Nat)}
    {start : RV32.State} {s : Paths} {p : Place} {others : List Place} {vs : List Word}
    (h : s.ended code = some (p, others)) (fits : s.Fits vs (.of code parts cells start)) :
    ∃ now, (∀ i < 32 + cells.length, Puts vs (p.row i) (held cells now i)) ∧
      (Gets code parts cells start code.length now ∨ ∃ q ∈ others, Settles vs q.guard true) := by
  unfold Paths.ended at h
  split at h
  · rename_i hs
    cases h
    obtain ⟨q, hq, now, holds⟩ := fits.one
    by_cases hi : q.index = code.length
    · have mem : q ∈ s.places.filter (·.index == code.length) :=
        List.mem_filter.2 ⟨hq, by simpa using hi⟩
      rw [hs] at mem
      cases List.mem_singleton.1 mem
      exact ⟨now, holds.row, .inl (hi ▸ holds.run rfl)⟩
    · have mem : p ∈ s.places.filter (·.index == code.length) := hs ▸ .head _
      obtain ⟨_, now, there⟩ := fits.sound.places p (List.mem_filter.1 mem).1
      exact ⟨now, there.row, .inr ⟨q, List.mem_filter.2 ⟨hq, by simpa using hi⟩, holds.guard⟩⟩
  · cases h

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

/-- The clause is true if one of its literals is. -/
theorem goal_holds {rows : Nat → Word} {others : List Lit} {next count : Nat} {l : Lit}
    (hl : l ∈ (goal others next count).fixed) (bit : l.bit < 32) (h : l.eval rows = true) :
    (goal others next count).Holds rows := by
  intro i hi
  have : i = 0 := by
    have : i < 1 := hi
    omega
  subst this
  exact .inl ⟨l, hl, bit, by simpa [Lit.eval] using h⟩

theorem goal_holds_of_ne {rows : Nat → Word} {others : List Lit} {next count k : Nat}
    (hk : k < count) (h : rows (next + k) ≠ 0#32) : (goal others next count).Holds rows := by
  have ⟨bit, hbit, one⟩ : ∃ bit < 32, (rows (next + k)).getLsbD bit = true := by
    apply Classical.byContradiction
    intro none
    refine h (BitVec.eq_of_getLsbD_eq fun bit hbit => ?_)
    cases hb : (rows (next + k)).getLsbD bit
    · simp
    · exact absurd ⟨bit, hbit, hb⟩ none
  refine goal_holds (l := ⟨next + k, bit, true⟩) (List.mem_append_right _ ?_) hbit (by simp [Lit.eval, one])
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, hk, bit, hbit, rfl⟩

/--
What a contradiction means at the end. The places hold `va` on one side and `vb` on the other one, with the
numbers `vs` in the rows. Then none of the literals `others` is true, and the places that count hold the same.
-/
theorem compare_same {width : Nat} {counts : Nat → Bool} {others : List Lit} {a b : Nat → Nat} {next : Nat}
    {families : List Family} {known : List Known} {vs : List Word} {va vb : Nat → Word}
    (contradiction : ∀ rows,
      (∀ f ∈ (compare width counts others a b next families known).families, f.Holds rows) →
      (∀ k ∈ (compare width counts others a b next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (rowa : ∀ i < width, Puts vs (a i) (va i)) (rowb : ∀ i < width, Puts vs (b i) (vb i)) :
    (∀ l ∈ others, ¬ Settles vs l true) ∧ ∀ i < width, counts i = true → va i = vb i := by
  unfold compare at contradiction
  simp only at contradiction
  generalize hplaces : toCompare width counts a b = places at contradiction
  -- the differences are in the rows behind the others
  let last := places.map fun i => va i ^^^ vb i
  let rows : Nat → Word := fun q => (vs ++ last).getD q 0#32
  have all : Starts (vs ++ last) rows := starts_getD _
  have first : Starts vs rows := all.of_prefix (List.prefix_append ..)
  have differences (k : Nat) (hk : k < places.length) :
      rows (next + k) = va places[k] ^^^ vb places[k] := by
    rw [hnext, all.behind (by simpa [last] using hk)]
    simp [last, List.getD, hk]
  have small (i : Nat) (hi : i ∈ places) : i < width := by
    subst hplaces
    simp only [toCompare, List.mem_filter, List.mem_range] at hi
    exact hi.1
  have impossible : ¬ (goal others next places.length).Holds rows := fun hgoal => by
    refine contradiction rows (fun f hf => ?_) (hknown rows first)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hgoal
    · rcases List.mem_append.1 hf with hf | hf
      · refine diffFamilies_hold (fun k hk => ?_) f hf
        have hs := small _ (List.getElem_mem hk)
        rw [differences k hk, rowa _ hs rows first, rowb _ hs rows first]
      · exact hfamilies rows first f hf
  refine ⟨fun l hl settles => impossible <|
    goal_holds (List.mem_append_left _ hl) settles.bit (settles.eval rows first), fun i hw hi => ?_⟩
  by_cases hrow : a i = b i
  · rw [← rowa i hw rows first, ← rowb i hw rows first, hrow]
  · apply Classical.byContradiction
    intro differ
    have hi : i ∈ places := by
      subst hplaces
      simp only [toCompare, List.mem_filter, List.mem_range]
      exact ⟨hw, by simp [hrow, hi]⟩
    obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hi
    refine impossible (goal_holds_of_ne hk ?_)
    rw [differences k hk, hik]
    simpa using differ

/-- If the cells that count hold the same, every byte does that may not differ by the claim. -/
theorem same_memory {c : Claim} {cells : List Cell} {s a b : RV32.State} (allows : c.Meets s.regs)
    (resta : ∀ address, (∀ cell ∈ cells.map (·.span s.regs), cell.2 ≤ (address - cell.1).toNat) →
      a.mem address = s.mem address)
    (restb : ∀ address, (∀ cell ∈ cells.map (·.span s.regs), cell.2 ≤ (address - cell.1).toNat) →
      b.mem address = s.mem address)
    (same : ∀ (i : Nat) (cell : Cell), cells[i]? = some cell → cell.scratch c = false →
      readMem a.mem (cell.address s.regs) cell.size = readMem b.mem (cell.address s.regs) cell.size)
    {address : Word} (h : ¬ c.mayDifferAt s.regs address) : a.mem address = b.mem address := by
  by_cases far : ∀ cell ∈ cells.map (·.span s.regs), cell.2 ≤ (address - cell.1).toNat
  · rw [resta address far, restb address far]
  · have ⟨cell, hc, near⟩ : ∃ cell ∈ cells, (address - cell.address s.regs).toNat < cell.size := by
      apply Classical.byContradiction
      intro none
      refine far fun a ha => ?_
      obtain ⟨cell, hc, rfl⟩ := List.mem_map.1 ha
      exact Nat.le_of_not_lt fun near => none ⟨cell, hc, near⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    cases scratch : cell.scratch c with
    | true => exact absurd (cell.scratch_holds allows scratch near) h
    | false => exact same_bytes cell.size_most (same i cell hi scratch) near

/--
The theorem behind every proof made here: if the empty clause follows from the clauses for the
claim, and some input counts, then both pieces of code do the same.
-/
theorem equivalent_of_derived (c : Claim) (cells : List Cell) (input : RV32.State) (allowed : c.Allows input)
    (left right : Plan) (room : Nat)
    (last : Derived (clauses (problem c cells left right) room) (knownFalse (problem c cells left right)))
    (h : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s allows => ?_⟩
  have hr := allows.meets
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  unfold problem at hp
  simp only at hp
  split at hp
  case h_1 => cases hp
  rename_i a ha
  split at hp
  case h_1 => cases hp
  rename_i b hb
  split at hp
  case h_2 => cases hp
  rename_i p lefts q rights hleft hright
  cases hp
  -- the numbers in the rows: first the registers and cells at the start, and the conditions
  have holds := layout_holds hr cells
  have width := holds.width
  let addresses := cells.map (·.span s.regs)
  have small : ∀ z ∈ byteRows 32 cells,
      z < (layout c cells).width ∧ byteOf (held addresses s z) 0 = held addresses s z := by
    intro z hz
    obtain ⟨j, cell, hj, single, rfl⟩ := byteRows_mem hz
    have here : addresses[j]? = some (cell.address s.regs, 1) := by
      simp [addresses, hj, Cell.span, Cell.size, single]
    have own := byteOf_read s.mem (cell.address s.regs) (n := 1) (k := 0) (by decide) (by decide)
    rw [BitVec.add_zero, ← read_one] at own
    exact ⟨width ▸ Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 here).1 32, held_cell s here ▸ own⟩
  have given : ∀ g ∈ givenRows (givenBytes c) 32 cells, g.1 < (layout c cells).width ∧ held addresses s g.1 = g.2 := by
    intro ⟨z, value⟩ hg
    obtain ⟨j, cell, number, hj, found, rfl, rfl⟩ := givenRows_mem hg
    have here : addresses[j]? = some (cell.address s.regs, cell.size) := by simp [addresses, hj, Cell.span]
    exact ⟨width ▸ Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 here).1 32,
      (held_cell s here).trans (Cell.given_holds allows found)⟩
  obtain ⟨first, next, places, began⟩ := start_rows (holds := held addresses s) hr
    (width ▸ Nat.le_add_right ..) (held_reg addresses s) small given
  have row (i : Nat) (hi : i < 32 + addresses.length) :
      Puts first ((start (layout c cells).width c.assume (byteRows 32 cells) (givenRows (givenBytes c) 32 cells)).row i)
        (held addresses s i) := by
    rw [start_row (width ▸ hi)]
    exact places i (width ▸ hi)
  have start : Began (layout c cells) (c.parts s.regs) addresses s first :=
    ⟨fun i => held_reg addresses s i ▸ places i.toNat (by have := i.isLt; omega), holds⟩
  -- then what each side puts there
  obtain ⟨va, lea, fa⟩ := side_fits ha start next began row <|
    ownBytes_hold (fun z hz => ⟨_, places z (small z hz).1, (small z hz).2.symm ▸ places z (small z hz).1⟩) (by simp)
  obtain ⟨vb, leb, fb⟩ := side_fits hb (start.mono lea) fa.sound.next (fun rows hrows =>
    ⟨(began rows (hrows.of_prefix lea)).row, fa.sound.families rows hrows, fa.sound.known rows hrows,
      fa.sound.results rows hrows, fa.sound.sums rows hrows⟩)
    (fun i hi => (row i hi).mono lea) fa.sound.facts
  obtain ⟨nowa, rowa, enda⟩ := Paths.ended_fits hleft fa
  obtain ⟨nowb, rowb, endb⟩ := Paths.ended_fits hright fb
  -- so both sides return, and nothing that counts can differ
  obtain ⟨returned, same⟩ := compare_same contradiction fb.sound.next fb.sound.families fb.sound.known
    (fun i hi => (rowa i (width ▸ hi)).mono leb) (fun i hi => rowb i (width ▸ hi))
  replace enda := enda.resolve_right fun ⟨q, hq, guard⟩ =>
    returned _ (List.mem_map_of_mem (List.mem_append_left _ hq)) (guard.mono leb)
  replace endb := endb.resolve_right fun ⟨q, hq, guard⟩ =>
    returned _ (List.mem_map_of_mem (List.mem_append_right _ hq)) guard
  have equal (i : Reg) (hi : i = 1#5 ∨ i ∉ c.mayDiffer) : read nowa.regs i = read nowb.regs i := by
    rw [← held_reg addresses, ← held_reg addresses]
    refine same i.toNat (by have := i.isLt; omega) ?_
    simp only [counts, i.isLt, ite_true]
    rcases hi with rfl | hi
    · rfl
    · simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact .inr fun reg hreg he => hi (BitVec.eq_of_toNat_eq he ▸ hreg)
  have enda' := enda.run
  have endb' := endb.run
  rw [ite_eq_left rfl] at enda' endb'
  refine ⟨_, _, enda', endb', ?_, (fun i hi => equal i (.inr hi)), fun address differ =>
    same_memory hr enda.rest endb.rest (fun i cell hi scratch => ?_) differ⟩
  · rw [equal 1#5 (.inl rfl)]
  · have here : addresses[i]? = some (cell.address s.regs, cell.size) := by simp [addresses, hi, Cell.span]
    have short : i < (cells.map (·.span s.regs)).length := (List.getElem?_eq_some_iff.1 here).1
    rw [← held_cell nowa here, ← held_cell nowb here]
    refine same (32 + i) (by omega) ?_
    simp [counts, hi, scratch]

end Matchmark.Prove.Sat
