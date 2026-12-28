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
gives up too early the clauses do not contradict each other, because a run may still be in the loop.

`equivalent_of_derived` is the theorem behind this. A proof about a claim is then nothing but this
theorem and the resolution steps that end with an empty clause.

How the results are compared at the end does not depend on the processor: `compare` adds the clauses for
it, and `compare_same` says what a contradiction means. `ArmCheck` uses both as well.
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
  | .multipleOf .. :: rest, r | .apart .. :: rest, r => conditionRows rest r
  | .below reg value :: rest, r =>
    value :: opRows .sltu (read r reg) value ++ conditionRows rest r

/-- Add the clauses for the conditions to the initial state. -/
def conditions : List Cond → State → State
  | [], s => s
  -- the solver does not learn which parts of memory are apart
  | .apart .. :: rest, s => conditions rest s
  | .multipleOf reg n :: rest, s =>
    conditions rest { s with known := .multiple (s.row reg.toNat) n :: s.known }
  | .eq reg value :: rest, s =>
    conditions rest { s with
      known := .value (s.row reg.toNat) value :: s.known
      constants := learn s.constants ⟨value, s.row reg.toNat⟩ }
  | .below reg value :: rest, s =>
    let z := s.next + 1
    let (fs, ks) := (opFamilies .sltu (s.row reg.toNat) s.next z).getD ([], [])
    conditions rest { s with
      next := s.next + 4
      families := fs ++ s.families
      known := .value s.next value :: .value z 1#32 :: ks ++ s.known }

/-- The start: register `i` is in row `i`, and `x0` is zero. -/
def start (assume : List Cond) : State :=
  conditions assume
    { row := .of (List.range 32), next := 32, families := [], known := [.value 0 0#32], results := .empty,
      constants := learn .empty ⟨0#32, 0⟩, sums := .empty }

/-- Follows one side by a plan, from the registers in the rows of `t`. -/
def side (code : List Encoded) (plan : List Nat) (t : State) (facts : Index Fact) : Option Paths :=
  match Paths.start code t facts with
  | none => none
  | some s => s.along code (lines code) plan

/-- The place behind the last instruction, and all others, from which the code still has to go on. -/
def Paths.ended (code : List Encoded) (s : Paths) : Option (Place × List Place) :=
  match s.places.filter (·.index == code.length) with
  | [p] => some (p, s.places.filter (·.index != code.length))
  | _ => none

/--
The registers that have to be compared bit by bit, because they count and end up in different rows, `a` on
one side and `b` on the other.
-/
def toCompare (counts : Nat → Bool) (a b : Nat → Nat) : List Nat :=
  (List.range 32).filter fun i => a i != b i && counts i

/-- Rows from `next` on hold the bits in which the compared registers differ. -/
def diffFamilies (a b : Nat → Nat) (next : Nat) : List Nat → List Family
  | [] => []
  | i :: rest => xorFamilies (a i) (b i) next ++ diffFamilies a b (next + 1) rest

/-- One of the literals `others` is true, or some bit is set in the `count` rows from `next` on. -/
def goal (others : List Lit) (next count : Nat) : Family where
  count := 1
  fixed := others ++
    (List.range count).flatMap fun k => (List.range 32).map fun bit => ⟨next + k, bit, true⟩

/--
What contradicts itself if both sides end with the same. The registers that count are in the rows `a` on one
side and `b` on the other, and `others` are literals that are true if a side has not returned. The rest are the
number of rows so far, the clauses about them, and what is known.
-/
def compare (counts : Nat → Bool) (others : List Lit) (a b : Nat → Nat) (next : Nat)
    (families : List Family) (known : List Known) : Problem :=
  let regs := toCompare counts a b
  { families := goal others next regs.length :: diffFamilies a b next regs ++ families
    known }

/-- The registers that count. The return address `x1` always does, as it is the place to which the code returns. -/
def counts (c : Claim) (i : Nat) : Bool := i == 1 || !c.mayDiffer.any fun reg => reg.toNat == i

/-- The clauses for a claim, with each side followed by its plan. -/
def problem (c : Claim) (left right : List Nat) : Option Problem :=
  let s := start c.assume
  match side c.left left s .empty with
  | none => none
  | some a =>
    -- the right side starts with the same registers, and may use what the left side calculated
    match side c.right right (a.state s.row) a.facts with
    | none => none
    | some b =>
      match a.ended c.left, b.ended c.right with
      | some (p, lefts), some (q, rights) =>
        some (compare (counts c) ((lefts ++ rights).map (·.guard)) p.row q.row b.next b.families b.known)
      | _, _ => none

/-- The smallest `depth` with `count ≤ 2 ^ depth`. -/
def depthFor (count : Nat) : Nat := if count ≤ 1 then 0 else (count - 1).log2 + 1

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
        refine ⟨fits.row, fits.families, fun k hk => ?_, fits.results, learn_holds hv fits.constants,
          fits.sums⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact Known.value_holds hv
        · exact fits.known k hk
      · exact fun c hc => hr c (.tail _ hc)
      · exact new
    | multipleOf reg n =>
      simp only [conditions, conditionRows]
      apply ih
      · refine ⟨fits.row, fits.families, fun k hk => ?_, fits.results, fits.constants, fits.sums⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact Known.multiple_holds (by rw [fits.row reg]; exact hr _ (.head _))
        · exact fits.known k hk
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
          refine ⟨fits.row, ?_, ?_, fits.results, fits.constants, fits.sums⟩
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

theorem start_fits {assume : List Cond} {rows : Nat → Word} {r : Regs}
    (hr : ∀ cond ∈ assume, cond.Holds r) (hrows : ∀ i : Reg, rows i.toNat = read r i)
    (new : ∀ j < (conditionRows assume r).length,
      rows (32 + j) = (conditionRows assume r).getD j 0#32) :
    (start assume).Fits rows r ∧ (start assume).next = 32 + (conditionRows assume r).length :=
  conditions_fits ⟨fun i => by simpa [Rows.of_apply, List.getD, i.isLt] using hrows i, by simp, by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    exact Known.value_holds (hrows 0#5), by simp, learn_holds (hrows 0#5) (by simp), by simp⟩ hr new

/-- The numbers in the rows at the start: the registers, and what the conditions need. -/
theorem start_rows {assume : List Cond} {r : Regs} (hr : ∀ cond ∈ assume, cond.Holds r) :
    ∃ vs, (start assume).next = vs.length ∧ ∀ rows, Starts vs rows → (start assume).Fits rows r := by
  let first := (List.range 32).map (fun i => read r (.ofNat 5 i)) ++ conditionRows assume r
  have began (rows : Nat → Word) (hrows : Starts first rows) :
      (start assume).Fits rows r ∧ (start assume).next = 32 + (conditionRows assume r).length := by
    refine start_fits hr (fun i => ?_) fun j hj => ?_
    · have := i.isLt
      rw [hrows.of_prefix (List.prefix_append ..) i.toNat (by simpa using this)]
      simp [List.getD, this]
    · simpa using hrows.behind hj
  refine ⟨first, ?_, fun rows hrows => (began rows hrows).1⟩
  rw [(began _ (starts_getD first)).2]
  simp [first]

theorem side_fits {code : List Encoded} {parts : List Region} {start : RV32.State} {plan : List Nat}
    {t : State} {facts : Index Fact} {s : Paths} {vs : List Word} (h : side code plan t facts = some s)
    (next : t.next = vs.length) (fits : ∀ rows, Starts vs rows → t.Fits rows start.regs)
    (holds : ∀ d ∈ facts, d.Holds vs) : ∃ vs', vs <+: vs' ∧ s.Fits vs' (Gets code parts start) := by
  unfold side at h
  split at h
  · cases h
  · rename_i hs
    exact Paths.along_fits (Paths.start_fits hs next fits holds) h

/--
The place behind the last instruction has some registers in its rows. The code returns with them, or
the run is still at one of the other places.
-/
theorem Paths.ended_fits {code : List Encoded} {parts : List Region} {start : RV32.State} {s : Paths}
    {p : Place} {others : List Place} {vs : List Word} (h : s.ended code = some (p, others))
    (fits : s.Fits vs (Gets code parts start)) :
    ∃ r, (∀ i : Reg, Puts vs (p.row i.toNat) (read r i)) ∧
      (Returns code parts ⟨read r 1#5 &&& 0xfffffffe#32, r, start.mem⟩ 0 start ∨
        ∃ q ∈ others, Settles vs q.guard true) := by
  unfold Paths.ended at h
  split at h
  · rename_i hs
    cases h
    obtain ⟨q, hq, r, holds⟩ := fits.one
    by_cases hi : q.index = code.length
    · have mem : q ∈ s.places.filter (·.index == code.length) :=
        List.mem_filter.2 ⟨hq, by simpa using hi⟩
      rw [hs] at mem
      cases List.mem_singleton.1 mem
      refine ⟨r, holds.row, .inl ?_⟩
      simpa [Gets, hi] using holds.run rfl
    · have mem : p ∈ s.places.filter (·.index == code.length) := hs ▸ .head _
      obtain ⟨_, r, there⟩ := fits.sound.places p (List.mem_filter.1 mem).1
      exact ⟨r, there.row, .inr ⟨q, List.mem_filter.2 ⟨hq, by simpa using hi⟩, holds.guard⟩⟩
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
What a contradiction means at the end. One side ends with the registers `ra` and the other one with `rb`, with
the numbers `vs` in the rows. Then none of the literals `others` is true, and the registers that count are
the same.
-/
theorem compare_same {counts : Nat → Bool} {others : List Lit} {a b : Nat → Nat} {next : Nat}
    {families : List Family} {known : List Known} {vs : List Word} {ra rb : Regs}
    (contradiction : ∀ rows, (∀ f ∈ (compare counts others a b next families known).families, f.Holds rows) →
      (∀ k ∈ (compare counts others a b next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (rowa : ∀ i : Reg, Puts vs (a i.toNat) (read ra i)) (rowb : ∀ i : Reg, Puts vs (b i.toNat) (read rb i)) :
    (∀ l ∈ others, ¬ Settles vs l true) ∧ ∀ i : Reg, counts i.toNat = true → read ra i = read rb i := by
  unfold compare at contradiction
  simp only at contradiction
  generalize hregs : toCompare counts a b = regs at contradiction
  -- the differences are in the rows behind the others
  let last := regs.map fun i => read ra (.ofNat 5 i) ^^^ read rb (.ofNat 5 i)
  let rows : Nat → Word := fun q => (vs ++ last).getD q 0#32
  have all : Starts (vs ++ last) rows := starts_getD _
  have first : Starts vs rows := all.of_prefix (List.prefix_append ..)
  have differences (k : Nat) (hk : k < regs.length) : rows (next + k) =
      read ra (.ofNat 5 regs[k]) ^^^ read rb (.ofNat 5 regs[k]) := by
    rw [hnext, all.behind (by simpa [last] using hk)]
    simp [last, List.getD, hk]
  have small (i : Nat) (hi : i ∈ regs) : i < 32 := by
    subst hregs
    simp only [toCompare, List.mem_filter, List.mem_range] at hi
    exact hi.1
  have impossible : ¬ (goal others next regs.length).Holds rows := fun hgoal => by
    refine contradiction rows (fun f hf => ?_) (hknown rows first)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hgoal
    · rcases List.mem_append.1 hf with hf | hf
      · refine diffFamilies_hold (fun k hk => ?_) f hf
        have hs := small _ (List.getElem_mem hk)
        have ea := rowa (.ofNat 5 regs[k]) rows first
        have eb := rowb (.ofNat 5 regs[k]) rows first
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at ea eb
        rw [differences k hk, ea, eb]
      · exact hfamilies rows first f hf
  refine ⟨fun l hl settles => impossible <|
    goal_holds (List.mem_append_left _ hl) settles.bit (settles.eval rows first), fun i hi => ?_⟩
  by_cases hrow : a i.toNat = b i.toNat
  · rw [← rowa i rows first, ← rowb i rows first, hrow]
  · apply Classical.byContradiction
    intro differ
    have hi : i.toNat ∈ regs := by
      subst hregs
      simp only [toCompare, List.mem_filter, List.mem_range]
      exact ⟨i.isLt, by simp [hrow, hi]⟩
    obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hi
    refine impossible (goal_holds_of_ne hk ?_)
    rw [differences k hk, hik]
    simpa using differ

/--
The theorem behind every proof made here: if the empty clause follows from the clauses for the
claim, and some input counts, then both pieces of code do the same.
-/
theorem equivalent_of_derived (c : Claim) (input : Regs) (allowed : c.Allows input) (left right : List Nat)
    (room : Nat)
    (last : Derived (clauses (problem c left right) room) (knownFalse (problem c left right)))
    (h : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s hr => ?_⟩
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
  -- the numbers in the rows: first the registers at the start, and the conditions
  obtain ⟨first, next, began⟩ := start_rows hr
  -- then what each side puts there
  obtain ⟨va, lea, fa⟩ := side_fits (parts := c.parts s.regs) ha next began (by simp)
  obtain ⟨vb, leb, fb⟩ := side_fits (parts := c.parts s.regs) (start := s) hb fa.sound.next (fun rows hrows =>
    ⟨(began rows (hrows.of_prefix lea)).row, fa.sound.families rows hrows, fa.sound.known rows hrows,
      fa.sound.results rows hrows, fa.sound.constants rows hrows, fa.sound.sums rows hrows⟩) fa.sound.facts
  obtain ⟨ra, rowa, enda⟩ := Paths.ended_fits hleft fa
  obtain ⟨rb, rowb, endb⟩ := Paths.ended_fits hright fb
  -- so both sides return, and no register that counts can differ
  obtain ⟨returned, same⟩ := compare_same contradiction fb.sound.next fb.sound.families fb.sound.known
    (fun i => (rowa i).mono leb) rowb
  replace enda := enda.resolve_right fun ⟨q, hq, guard⟩ =>
    returned _ (List.mem_map_of_mem (List.mem_append_left _ hq)) (guard.mono leb)
  replace endb := endb.resolve_right fun ⟨q, hq, guard⟩ =>
    returned _ (List.mem_map_of_mem (List.mem_append_right _ hq)) guard
  have equal (i : Reg) (hi : i = 1#5 ∨ i ∉ c.mayDiffer) : read ra i = read rb i := by
    refine same i ?_
    rcases hi with rfl | hi
    · rfl
    · simp only [counts, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact .inr fun reg hreg he => hi (BitVec.eq_of_toNat_eq he ▸ hreg)
  refine ⟨_, _, enda, endb, ?_, (fun i hi => equal i (.inr hi)), fun _ _ => rfl⟩
  rw [equal 1#5 (.inl rfl)]

end Matchmark.Prove.Sat
