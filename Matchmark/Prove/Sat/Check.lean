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

`equivalent_of_derived` is the theorem behind this. A proof about a claim is then nothing but this
theorem and the resolution steps that end with an empty clause.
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
  | .multipleOf .. :: rest, s | .apart .. :: rest, s => conditions rest s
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
      constants := learn .empty ⟨0#32, 0⟩ }

/-- Follows one side for at most `limit` steps, from the registers in the rows of `t`. -/
def side (code : List Word) (limit : Nat) (t : State) (facts : Index Fact) : Option Paths :=
  match Paths.start code t facts with
  | none => none
  | some s => Paths.follow code (lines code) limit s

/-- The place behind the last instruction, and those from which the code still has to go on. -/
def Paths.ended (code : List Word) (s : Paths) : Option (Place × List Place) :=
  match s.places.reverse with
  | [] => none
  | p :: others => if p.index = code.length then some (p, others) else none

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

/--
The clause that says the run is at one of the places `others`, or some bit is set in the `count` rows
from `next` on.
-/
def goal (others : List Place) (next count : Nat) : Family where
  count := 1
  fixed := others.map (·.guard) ++
    (List.range count).flatMap fun k => (List.range 32).map fun bit => ⟨next + k, bit, true⟩

/-- The clauses for a claim, with both sides followed for at most `limit` steps. -/
def problem (c : Claim) (limit : Nat) : Option Problem :=
  let s := start c.assume
  match side c.left limit s .empty with
  | none => none
  | some a =>
    -- the right side starts with the same registers, and may use what the left side calculated
    match side c.right limit (a.state s.row) a.facts with
    | none => none
    | some b =>
      match a.ended c.left, b.ended c.right with
      | some (p, left), some (q, right) =>
        let regs := toCompare c p.row q.row
        some {
          families := goal (left ++ right) b.next regs.length ::
            diffFamilies p.row q.row b.next regs ++ b.families
          known := b.known }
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
        refine ⟨fits.row, fits.families, fun k hk => ?_, fits.results, learn_holds hv fits.constants⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact Known.value_holds hv
        · exact fits.known k hk
      · exact fun c hc => hr c (.tail _ hc)
      · exact new
    | multipleOf _ _ =>
      simp only [conditions, conditionRows]
      exact ih fits (fun c hc => hr c (.tail _ hc)) new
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

theorem start_fits {assume : List Cond} {rows : Nat → Word} {r : Regs}
    (hr : ∀ cond ∈ assume, cond.Holds r) (hrows : ∀ i : Reg, rows i.toNat = read r i)
    (new : ∀ j < (conditionRows assume r).length,
      rows (32 + j) = (conditionRows assume r).getD j 0#32) :
    (start assume).Fits rows r ∧ (start assume).next = 32 + (conditionRows assume r).length :=
  conditions_fits ⟨fun i => by simpa [Rows.of_apply, List.getD, i.isLt] using hrows i, by simp, by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    exact Known.value_holds (hrows 0#5), by simp, learn_holds (hrows 0#5) (by simp)⟩ hr new

theorem side_fits {code : List Word} {limit : Nat} {t : State} {facts : Index Fact} {s : Paths}
    {vs : List Word} {r : Regs} (h : side code limit t facts = some s) (next : t.next = vs.length)
    (fits : ∀ rows, Starts vs rows → t.Fits rows r) (holds : ∀ d ∈ facts, d.Holds vs) :
    ∃ vs', vs <+: vs' ∧ s.Fits vs' (Gets code r) := by
  unfold side at h
  split at h
  · cases h
  · rename_i hs
    exact Paths.follow_fits (Paths.start_fits hs next fits holds) h

/--
The place behind the last instruction has some registers in its rows. The code returns with them, or
the run is still at one of the other places.
-/
theorem Paths.ended_fits {code : List Word} {s : Paths} {p : Place} {others : List Place}
    {vs : List Word} {r : Regs} (h : s.ended code = some (p, others)) (fits : s.Fits vs (Gets code r)) :
    ∃ r', (∀ i : Reg, Puts vs (p.row i.toNat) (read r' i)) ∧
      ((∀ mem, Returns code [] ⟨read r' 1#5 &&& 0xfffffffe#32, r', mem⟩ 0 ⟨r, mem⟩) ∨
        ∃ q ∈ others, Settles vs q.guard true) := by
  unfold Paths.ended at h
  split at h
  · cases h
  · rename_i hs
    split at h
    · rename_i hi
      cases h
      have mem (q : Place) : q ∈ s.places ↔ q = p ∨ q ∈ others := by
        rw [← List.mem_reverse, hs, List.mem_cons]
      obtain ⟨q, hq, r', holds⟩ := fits.one
      rcases (mem q).1 hq with rfl | hq
      · refine ⟨r', holds.row, .inl ?_⟩
        simpa [Gets, hi] using holds.run rfl
      · obtain ⟨_, r', there⟩ := fits.sound.places p ((mem p).2 (.inl rfl))
        exact ⟨r', there.row, .inr ⟨q, hq, holds.guard⟩⟩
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
theorem goal_holds {rows : Nat → Word} {others : List Place} {next count : Nat} {l : Lit}
    (hl : l ∈ (goal others next count).fixed) (bit : l.bit < 32) (h : l.eval rows = true) :
    (goal others next count).Holds rows := by
  intro i hi
  have : i = 0 := by
    have : i < 1 := hi
    omega
  subst this
  exact .inl ⟨l, hl, bit, by simpa [Lit.eval] using h⟩

theorem goal_holds_of_open {rows : Nat → Word} {others : List Place} {next count : Nat} {q : Place}
    (hq : q ∈ others) (bit : q.guard.bit < 32) (h : q.guard.eval rows = true) :
    (goal others next count).Holds rows :=
  goal_holds (List.mem_append_left _ (List.mem_map_of_mem hq)) bit h

theorem goal_holds_of_ne {rows : Nat → Word} {others : List Place} {next count k : Nat}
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
The theorem behind every proof made here: if the empty clause follows from the clauses for the
claim, and some input counts, then both pieces of code do the same.
-/
theorem equivalent_of_derived (c : Claim) (input : Regs) (allowed : c.Allows input) (empty : c.memory = []) (limit room : Nat)
    (last : Derived (clauses (problem c limit) room) (knownFalse (problem c limit)))
    (h : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun ⟨r, mem⟩ hr => ?_⟩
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
  rename_i p left q right hleft hright
  cases hp
  generalize hregs : toCompare c p.row q.row = regs at contradiction
  -- the numbers in the rows: first the registers at the start, and the conditions
  let first := (List.range 32).map (fun i => read r (.ofNat 5 i)) ++ conditionRows c.assume r
  have began (rows : Nat → Word) (hrows : Starts first rows) :
      (start c.assume).Fits rows r ∧ (start c.assume).next = 32 + (conditionRows c.assume r).length := by
    refine start_fits hr (fun i => ?_) fun j hj => ?_
    · have := i.isLt
      rw [hrows.of_prefix (List.prefix_append ..) i.toNat (by simpa using this)]
      simp [List.getD, this]
    · simpa using hrows.behind hj
  have next : (start c.assume).next = first.length := by
    rw [(began _ (starts_getD first)).2]
    simp [first]
  -- then what each side puts there
  obtain ⟨va, lea, fa⟩ := side_fits ha next (fun rows hrows => (began rows hrows).1) (by simp)
  obtain ⟨vb, leb, fb⟩ := side_fits hb fa.sound.next (fun rows hrows =>
    ⟨(began rows (hrows.of_prefix lea)).1.row, fa.sound.families rows hrows, fa.sound.known rows hrows,
      fa.sound.results rows hrows, fa.sound.constants rows hrows⟩) fa.sound.facts
  obtain ⟨ra, rowa, enda⟩ := Paths.ended_fits hleft fa
  obtain ⟨rb, rowb, endb⟩ := Paths.ended_fits hright fb
  -- and the differences at the end
  let last := regs.map fun i => read ra (.ofNat 5 i) ^^^ read rb (.ofNat 5 i)
  let rows : Nat → Word := fun q => (vb ++ last).getD q 0#32
  have all : Starts (vb ++ last) rows := starts_getD _
  have allb : Starts vb rows := all.of_prefix (List.prefix_append ..)
  have alla : Starts va rows := allb.of_prefix leb
  replace rowa := fun i => rowa i rows alla
  replace rowb := fun i => rowb i rows allb
  have differences (k : Nat) (hk : k < regs.length) : rows (b.next + k) =
      read ra (.ofNat 5 regs[k]) ^^^ read rb (.ofNat 5 regs[k]) := by
    rw [fb.sound.next, all.behind (by simpa [last] using hk)]
    simp [last, List.getD, hk]
  have small (i : Nat) (hi : i ∈ regs) : i < 32 := by
    subst hregs
    simp only [toCompare, List.mem_filter, List.mem_range] at hi
    exact hi.1
  have impossible : ¬ (goal (left ++ right) b.next regs.length).Holds rows := fun hgoal => by
    refine contradiction rows (fun f hf => ?_) (fb.sound.known rows allb)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hgoal
    · rcases List.mem_append.1 hf with hf | hf
      · refine diffFamilies_hold (fun k hk => ?_) f hf
        have hs := small _ (List.getElem_mem hk)
        have ea := rowa (.ofNat 5 regs[k])
        have eb := rowb (.ofNat 5 regs[k])
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at ea eb
        rw [differences k hk, ea, eb]
      · exact fb.sound.families rows allb f hf
  -- so both sides return, and no compared register can differ
  replace enda := enda.resolve_right fun ⟨q, hq, guard⟩ => impossible <|
    goal_holds_of_open (List.mem_append_left _ hq) guard.bit (guard.eval rows alla)
  replace endb := endb.resolve_right fun ⟨q, hq, guard⟩ => impossible <|
    goal_holds_of_open (List.mem_append_right _ hq) guard.bit (guard.eval rows allb)
  have same (i : Reg) (hi : i.toNat ∈ regs) : read ra i = read rb i := by
    apply Classical.byContradiction
    intro differ
    obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hi
    refine impossible (goal_holds_of_ne hk ?_)
    rw [differences k hk, hik]
    simpa using differ
  have equal (i : Reg) (hi : i = 1#5 ∨ i ∉ c.mayDiffer) : read ra i = read rb i := by
    by_cases hrow : p.row i.toNat = q.row i.toNat
    · rw [← rowa i, ← rowb i, hrow]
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
  have parts : c.parts r = [] := by simp [Claim.parts, empty]
  refine ⟨_, _, parts ▸ enda mem, parts ▸ endb mem, ?_, (fun i hi => equal i (.inr hi)), ?_⟩
  · rw [equal 1#5 (.inl rfl)]
  · intro address _
    rfl

end Matchmark.Prove.Sat
