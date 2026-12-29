/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Statement
import Matchmark.Prove.Loops
import Matchmark.Prove.Sat.Load

/-!
# Rounds of two loops from the solver

Two loops that go round together are proved with a connecting statement: what holds each time both are at their
start, after `k` rounds. `Returns.together` takes three lemmas from it, about the start, one round and the finish.
`InStep` proves them with tactics. Here the solver does: each lemma is a problem of its own, and a contradiction in
its clauses proves the lemma.

Each problem starts both sides at a place where the statement says what the registers hold. A register that the
statement fixes gets the rows of its value, calculated from the registers at the start and from `k`; one that it
leaves open gets a row of its own, which can hold anything. Then each side is followed as `Paths.follow` follows
code, with all its branches, but only up to the start of its loop again, or for the finish up to its `ret`. At the
end the clauses compare what the statement says with what the rows hold:

- for the start, both sides go from the first instruction to the start of their loop, and the statement holds there
  with `k = 0`;
- for a round, `k` is below the number of rounds, both sides go once round their loop, and the statement holds
  with `k + 1`;
- for the finish, `k` is the number of rounds, both sides return, and they agree as the claim says.

Each problem also says that no run is anywhere else at the end, such as out of the loop in the middle of a round.

`equivalent_of_rounds` is the theorem behind such a proof. A statement that is wrong only leaves clauses without a
contradiction.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32
open InStep (Statement Linear)

/-! ## Values that the rows calculate -/

/-- A value from the registers at the start and from `k`, the rounds done. -/
inductive Expr
  | reg (r : Reg)
  | rounds
  | const (w : Word)
  | op (o : Op) (a b : Expr)

def Expr.eval (s : Regs) (k : Word) : Expr → Word
  | .reg r => read s r
  | .rounds => k
  | .const w => w
  | .op o a b => o.eval (a.eval s k) (b.eval s k)

/-- The power of two that a number is, below 32. -/
def powerOf (w : Word) : Option Nat := (List.range 32).find? fun j => BitVec.ofNat 32 (2 ^ j) == w

theorem powerOf_eq {w : Word} {j : Nat} (h : powerOf w = some j) : BitVec.ofNat 32 (2 ^ j) = w ∧ j < 32 := by
  unfold powerOf at h
  have found := List.find?_some h
  have mem := List.mem_of_find?_eq_some h
  simp only [beq_iff_eq, List.mem_range] at found mem
  exact ⟨found, mem⟩

/-- `e` times a number that is a power of two, or one below zero. -/
def times (f : Word) (e : Expr) : Option Expr :=
  match powerOf f with
  | some j => some (.op .sll e (.const (.ofNat 32 j)))
  | none =>
    match powerOf (0#32 - f) with
    | some j => some (.op .sub (.const 0#32) (.op .sll e (.const (.ofNat 32 j))))
    | none => none

theorem shift_eval (x : Word) {j : Nat} (hj : j < 32) : Op.eval .sll x (.ofNat 32 j) = BitVec.ofNat 32 (2 ^ j) * x := by
  have : (BitVec.ofNat 32 j &&& 31#32) = BitVec.ofNat 32 j := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : j % 4294967296 = j := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 5) (by omega)
  simp only [Op.eval, this]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt (show j < 4294967296 by omega)]
  rw [Nat.mul_comm]

theorem times_eval {f : Word} {e e' : Expr} (h : times f e = some e') (s : Regs) (k : Word) :
    e'.eval s k = f * e.eval s k := by
  unfold times at h
  split at h
  · rename_i j hj
    cases h
    obtain ⟨rfl, lt⟩ := powerOf_eq hj
    exact shift_eval _ lt
  · split at h
    · rename_i j hj
      cases h
      obtain ⟨eq, lt⟩ := powerOf_eq hj
      have := shift_eval (e.eval s k) lt
      simp only [Expr.eval, Op.eval] at this ⊢
      rw [this, eq]
      simp [BitVec.sub_eq_add_neg, BitVec.neg_mul]
    · cases h

/-- A value of `InStep` as such an expression, if each factor is a power of two or one below zero. -/
def ofLinear (v : Linear) : Option Expr := do
  let sum ← v.terms.foldlM (fun sum (factor, reg) => (times factor (.reg reg)).map (.op .add sum)) (.const 0#32)
  let k ← times v.perRound .rounds
  return .op .add (.op .add sum (.const v.constant)) k

theorem ofLinear_eval {v : Linear} {e : Expr} (h : ofLinear v = some e) (s : Regs) (k : Word) :
    e.eval s k = v.eval s k := by
  have terms (ts : List (Word × Reg)) (start : Expr) (sum : Expr)
      (h : ts.foldlM (fun sum (factor, reg) => (times factor (.reg reg)).map (.op .add sum)) start = some sum) :
      sum.eval s k = ts.foldl (fun sum (factor, reg) => sum + factor * read s reg) (start.eval s k) := by
    induction ts generalizing start with
    | nil =>
      cases h
      rfl
    | cons t rest ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, ⟨term, ht, rfl⟩, h⟩ := h
      rw [ih _ h, List.foldl_cons]
      simp [Expr.eval, Op.eval, times_eval ht]
  simp only [ofLinear, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sum, hs, kterm, hk, h⟩ := h
  cases h
  simp only [Expr.eval, Op.eval, terms _ _ _ hs, times_eval hk, Linear.eval]

/-! ## Rows for values -/

/-- Registers 1 and 2 in rows `x` and `y`, the others as in `base`. -/
def twoRows (base : Rows) (x y : Nat) : Rows := setRow (setRow base 1#5 x) 2#5 y

/-- A row with the result of `o` on the numbers in rows `x` and `y`. `base` has the registers at the start. -/
def Paths.calc (s : Paths) (base : Rows) (o : Op) (x y : Nat) : Option (Nat × Paths) :=
  (Sat.step (s.state (twoRows base x y)) (.reg o 3#5 1#5 2#5)).map fun t => (t.row 3, s.having t)

/-- A row with this number. -/
def Paths.constant (s : Paths) (base : Rows) (w : Word) : Option (Nat × Paths) :=
  (Sat.step (s.state base) (.lui 3#5 w)).map fun t => (t.row 3, s.having t)

/-- A row with the value of `e`, with `k` in row `k`. -/
def Paths.expr (s : Paths) (base : Rows) (k : Nat) : Expr → Option (Nat × Paths)
  | .reg r => some (base r.toNat, s)
  | .rounds => some (k, s)
  | .const w => s.constant base w
  | .op o a b =>
    match s.expr base k a with
    | none => none
    | some (x, s) =>
      match s.expr base k b with
      | none => none
      | some (y, s) => s.calc base o x y

/-- A new row, about which there are no clauses. -/
def Paths.fresh (s : Paths) : Nat × Paths := (s.next, { s with next := s.next + 1 })

/-- Row `z` holds `w`. -/
def Paths.knowing (s : Paths) (z : Nat) (w : Word) : Paths := { s with known := .value z w :: s.known }

section Values

variable {s s' : Paths} {vs : List Word} {course : Course}

theorem Paths.calc_holds {base : Rows} {r : Regs} {o : Op} {x y z : Nat} {a b : Word} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hx : Puts vs x a) (hy : Puts vs y b)
    (h : s.calc base o x y = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (o.eval a b) := by
  unfold Paths.calc at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have two (i : Reg) : Puts vs (twoRows base x y i.toNat) (read (write (write r 1#5 a) 2#5 b) i) :=
    fun rows hr => setRow_fits (fun i => setRow_fits (fun i => regs i rows hr) (hx rows hr) i) (hy rows hr) i
  have ⟨sound', fits⟩ := Paths.having_holds sound two ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.constant_holds {base : Rows} {r : Regs} {w : Word} {z : Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (h : s.constant base w = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z w := by
  unfold Paths.constant at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have ⟨sound', fits⟩ := Paths.having_holds sound regs ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.expr_holds {base : Rows} {r : Regs} {k z : Nat} {kv : Word} (e : Expr) (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hk : Puts vs k kv) (h : s.expr base k e = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (e.eval r kv) := by
  induction e generalizing s vs z s' with
  | reg i =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, regs i⟩
  | rounds =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, hk⟩
  | const w => exact constant_holds sound regs h
  | op o a b iha ihb =>
    simp only [Paths.expr] at h
    split at h
    · cases h
    · rename_i x s1 ha
      split at h
      · cases h
      · rename_i y s2 hb
        obtain ⟨vs1, le1, sound1, places1, hx⟩ := iha sound regs hk ha
        obtain ⟨vs2, le2, sound2, places2, hy⟩ :=
          ihb sound1 (fun i => (regs i).mono le1) (hk.mono le1) hb
        obtain ⟨vs3, le3, sound3, places3, hz⟩ :=
          calc_holds sound2 (fun i => (regs i).mono (le1.trans le2)) (hx.mono le2) hy h
        exact ⟨vs3, le1.trans (le2.trans le3), sound3, places3.trans (places2.trans places1), hz⟩

theorem Paths.fresh_holds (sound : s.Sound vs course) (v : Word) :
    s.fresh.2.Sound (vs ++ [v]) course ∧ s.fresh.2.places = s.places ∧ Puts (vs ++ [v]) s.fresh.1 v := by
  refine ⟨sound.add (more := [v]) (fs := []) (by simp) fun d hd => .inr hd, rfl, fun rows hr => ?_⟩
  rw [Paths.fresh, sound.next]
  exact hr.behind (j := 0) (by simp)

theorem Paths.knowing_holds {z : Nat} {w : Word} (sound : s.Sound vs course) (hz : Puts vs z w) :
    (s.knowing z w).Sound vs course := by
  have := sound.more (more := []) (fs := []) (ks := [.value z w]) (sums := s.sums) (facts := s.facts) (by simp)
    (fun rows hr k hk => by
      cases List.mem_singleton.1 hk
      exact Known.value_holds (hz rows (by simpa using hr)))
    (fun rows hr => sound.sums rows (by simpa using hr)) (fun d hd => .inr hd)
  simpa [Paths.knowing] using this

end Values

/-! ## The registers of a side -/

/-- A row for each of the places, from `pick`. -/
def Paths.rowsBy (pick : Paths → Nat → Option (Nat × Paths)) : Paths → List Nat → Option (List Nat × Paths)
  | s, [] => some ([], s)
  | s, i :: rest =>
    match pick s i with
    | none => none
    | some (z, s) =>
      match rowsBy pick s rest with
      | none => none
      | some (zs, s) => some (z :: zs, s)

theorem Paths.rowsBy_holds {course : Course} {pick : Paths → Nat → Option (Nat × Paths)} {val : Nat → Word}
    {first : List Word} {places : List Nat}
    (hpick : ∀ s s' vs i z, i ∈ places → first <+: vs → s.Sound vs course → pick s i = some (z, s') →
      ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (val i)) :
    ∀ {s s' : Paths} {vs : List Word} {zs : List Nat} {is : List Nat}, (∀ i ∈ is, i ∈ places) → first <+: vs →
      s.Sound vs course → Paths.rowsBy pick s is = some (zs, s') →
      ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ zs.length = is.length ∧
        ∀ j < is.length, Puts vs' (zs.getD j 0) (val (is.getD j 0)) := by
  intro s s' vs zs is
  induction is generalizing s vs zs with
  | nil =>
    intro _ _ sound h
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, rfl, by simp⟩
  | cons i rest ih =>
    intro inside le sound h
    simp only [Paths.rowsBy] at h
    split at h
    · cases h
    · rename_i z s1 hi
      split at h
      · cases h
      · rename_i zs' s2 hrest
        cases h
        obtain ⟨vs1, le1, sound1, places1, hz⟩ := hpick _ _ _ _ _ (inside i (.head _)) le sound hi
        obtain ⟨vs2, le2, sound2, places2, length, hzs⟩ :=
          ih (fun j hj => inside j (.tail _ hj)) (le.trans le1) sound1 hrest
        refine ⟨vs2, le1.trans le2, sound2, places2.trans places1, by simp [length], fun j hj => ?_⟩
        cases j with
        | zero => simpa using hz.mono le2
        | succ j => simpa using hzs j (by simpa using hj)

/-- Whether a part of the statement is about register `i` on this side. -/
def about (right : Bool) (i : Nat) : InStep.Fact → Bool
  | .linear r reg _ => r == right && reg.toNat == i
  | .same a b => if right then b.toNat == i else a.toNat == i

/--
The row for register `i` on one side when `k` rounds are done, with `k` in row `k`. A register that the side does
not write is as at the start. One that the statement gives a value gets the rows that calculate it. On the right, one
that is the same as a register on the left gets its row from `left`. All others get a row of their own.
-/
def Paths.sideRow (st : Statement) (right : Bool) (written : List Reg) (base : Rows) (k : Nat) (left : Nat → Nat)
    (s : Paths) (i : Nat) : Option (Nat × Paths) :=
  if written.any (·.toNat == i) then
    match st.facts.find? (about right i) with
    | some (.linear _ _ v) => (ofLinear v).bind (s.expr base k)
    | some (.same a _) => if right then some (left a.toNat, s) else some s.fresh
    | none => some s.fresh
  else some (base i, s)

/-- The rows of the registers on one side. -/
def Paths.side (st : Statement) (right : Bool) (base : Rows) (k : Nat) (left : Nat → Nat) (s : Paths) :
    Option (List Nat × Paths) :=
  s.rowsBy (Paths.sideRow st right (if right then st.rightWritten else st.leftWritten) base k left) (List.range 32)

theorem not_written {written : List Reg} {i : Nat} (hi : i < 32) (h : ¬ written.any (·.toNat == i) = true) :
    BitVec.ofNat 5 i ∉ written := by
  intro mem
  refine h (List.any_eq_true.2 ⟨_, mem, ?_⟩)
  simp [Nat.mod_eq_of_lt hi]

theorem Paths.sideRow_holds {course : Course} {st : Statement} {right : Bool} {written : List Reg} {base : Rows}
    {k : Nat} {left : Nat → Nat} {s s' : Paths} {vs : List Word} {start l r : Regs} {kv : Word} {i z : Nat}
    (hi : i < 32) (facts : ∀ f ∈ st.facts, f.Holds start kv l r = true)
    (frame : ∀ x, x ∉ written → read (if right then r else l) x = read start x)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i)) (hk : Puts vs k kv)
    (hleft : right = true → ∀ i : Reg, Puts vs (left i.toNat) (read l i))
    (sound : s.Sound vs course) (h : s.sideRow st right written base k left i = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      Puts vs' z (read (if right then r else l) (.ofNat 5 i)) := by
  unfold Paths.sideRow at h
  by_cases w : written.any (·.toNat == i) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true w)] at h
    cases found : st.facts.find? (about right i) with
    | none =>
      rw [found] at h
      cases h
      have ⟨sound2, places2, hz⟩ := Paths.fresh_holds sound (read (if right then r else l) (.ofNat 5 i))
      exact ⟨_, List.prefix_append .., sound2, places2, hz⟩
    | some f =>
      rw [found] at h
      have mem := List.mem_of_find?_eq_some found
      have is := List.find?_some found
      have holds := facts _ mem
      cases f with
      | linear r' reg v =>
        simp only at h
        obtain ⟨e, he, hz⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨vs2, le2, sound2, places2, hz⟩ := Paths.expr_holds e sound regs hk hz
        refine ⟨vs2, le2, sound2, places2, ?_⟩
        simp only [about, Bool.and_eq_true, beq_iff_eq] at is
        obtain ⟨hr, hreg⟩ := is
        subst hreg
        subst hr
        rw [ofLinear_eval he] at hz
        cases r' <;> simp only [InStep.Fact.Holds, beq_iff_eq] at holds <;>
          simpa [holds] using hz
      | same a b =>
        cases right with
        | false =>
          simp only at h
          cases h
          have ⟨sound2, places2, hz⟩ := Paths.fresh_holds sound (read l (.ofNat 5 i))
          exact ⟨_, List.prefix_append .., sound2, places2, by simpa [Paths.fresh] using hz⟩
        | true =>
          simp only [ite_true] at h
          cases h
          simp only [about, ite_true, beq_iff_eq] at is
          subst is
          simp only [InStep.Fact.Holds, beq_iff_eq] at holds
          refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
          simpa [← holds] using hleft rfl a
  · rw [ite_eq_right_iff.2 (fun h => absurd h w)] at h
    cases h
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    have := regs (.ofNat 5 i)
    rw [frame _ (not_written hi w)]
    simpa [Nat.mod_eq_of_lt hi] using this

/--
The rows of a side hold its registers, if the statement holds with `k` in row `k`. On the right, `left` has to hold
the registers of the left side.
-/
theorem Paths.side_holds {course : Course} {st : Statement} {right : Bool} {base : Rows} {k : Nat} {left : Nat → Nat}
    {s s' : Paths} {vs : List Word} {zs : List Nat} {start l r : Regs} {kv : Word}
    (facts : ∀ f ∈ st.facts, f.Holds start kv l r = true)
    (frame : ∀ x, x ∉ (if right then st.rightWritten else st.leftWritten) →
      read (if right then r else l) x = read start x)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i)) (hk : Puts vs k kv)
    (hleft : right = true → ∀ i : Reg, Puts vs (left i.toNat) (read l i))
    (sound : s.Sound vs course) (h : s.side st right base k left = some (zs, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      ∀ i : Reg, Puts vs' ((Rows.of zs) i.toNat) (read (if right then r else l) i) := by
  obtain ⟨vs', le, sound', places, length, rows⟩ := Paths.rowsBy_holds
    (val := fun i => read (if right then r else l) (.ofNat 5 i)) (first := vs) (places := List.range 32)
    (fun s s' vs1 i z hi le1 sound1 h =>
      Paths.sideRow_holds (List.mem_range.1 hi) facts frame (fun i => (regs i).mono le1) (hk.mono le1)
        (fun hr i => (hleft hr i).mono le1) sound1 h)
    (fun i hi => hi) List.prefix_rfl sound h
  refine ⟨vs', le, sound', places, fun i => ?_⟩
  have := rows i.toNat (by simp [i.isLt])
  simpa [Rows.of_apply, List.getD, i.isLt] using this

/-! ## One side up to a place -/

theorem reaches_snoc {code : List Encoded} {parts : List Region} {index index' index'' : Nat}
    {s s' s'' : RV32.State} (h : Reaches code parts index s index' s')
    (last : RV32.step code parts index' s' = some (.at index'' s'')) : Reaches code parts index s index'' s'' := by
  induction h with
  | refl => exact .step last .refl
  | step first _ ih => exact .step first (ih last)

/--
What the rows are about on the way of one side from instruction `from'` in state `l`: a state that the code gets to
from there, with the same memory. Behind the last instruction it has returned.
-/
def Course.leg (code : List Encoded) (parts : List Region) (from' : Nat) (l : RV32.State) : Course :=
  ⟨[], fun index now => now.mem = l.mem ∧
    (index = code.length → Returns code parts ⟨read now.regs 1#5 &&& 0xfffffffe#32, now.regs, now.mem⟩ from' l) ∧
    (index < code.length → Reaches code parts from' l index now)⟩

theorem Course.leg_follows (code : List Encoded) (parts : List Region) (from' : Nat) (l : RV32.State) :
    (Course.leg code parts from' l).Follows code parts where
  step := fun ⟨mem, _, reaches⟩ hi hi' hs rest =>
    ⟨(funext fun address => rest address (by simp [Course.leg])).trans mem, fun h => absurd h (by omega),
      fun _ => reaches_snoc (reaches hi) hs⟩
  exit := fun ⟨mem, _, reaches⟩ hi hs =>
    ⟨mem, fun _ => Returns.of_reaches (reaches hi) (.ret hs), fun h => absurd h (Nat.lt_irrefl _)⟩
  nowhere := fun ⟨mem, _, _⟩ => ⟨mem, fun h => absurd h (by simp [nowhere]), fun h => absurd h (by simp [nowhere])⟩

/-- The turns for one side: those of the indices, but the start of the loop goes after all others. -/
def legOrder (code : List Encoded) (head : Nat) : Order :=
  ⟨.ofList 8 ((List.range (code.length + 2)).map fun i => if i = head then code.length + 2 else i), [], []⟩

/-- No cells of memory: a load or store that is no lookup in a table ends the problem. -/
def emptyLayout : Layout := { width := 32, slots := .empty }

/-- Goes on until the first open place has its turn behind the last instruction, for at most `limit` steps. -/
def Paths.legFollow (code : List Encoded) (at' : Index (Encoded × Nat)) (layout : Layout) (order : Option Order) :
    Nat → Paths → Option Paths
  | 0, s => some s
  | limit + 1, s =>
    match s.places with
    | [] => none
    | p :: _ =>
      if code.length ≤ p.turn then some s
      else
        match s.step code at' layout order with
        | none => none
        | some s => s.ready (legFollow code at' layout order limit)

section Legs

variable {code : List Encoded} {parts : List Region} {start : RV32.State} {layout : Layout} {course : Course}
  {s s' : Paths} {vs : List Word}

theorem Paths.legFollow_fits {order : Option Order} {limit : Nat} (follows : course.Follows code parts)
    (fits : s.Fits vs course) (began : Began layout parts course.cells start vs)
    (h : Paths.legFollow code (lines code) layout order limit s = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Fits vs' course := by
  induction limit generalizing s vs with
  | zero =>
    cases h
    exact ⟨vs, List.prefix_rfl, fits⟩
  | succ limit ih =>
    unfold Paths.legFollow at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨vs, List.prefix_rfl, fits⟩
      · split at h
        · cases h
        · rename_i s1 hs
          rw [Paths.ready_eq] at h
          obtain ⟨vs1, le1, sound, one⟩ := Paths.step_holds follows fits.sound began hs
          obtain ⟨vs2, le2, fits'⟩ := ih ⟨sound, one fits.one⟩ (began.mono le1) h
          exact ⟨vs2, le1.trans le2, fits'⟩

/-- The one place at this instruction, and all others. -/
def Paths.landed (s : Paths) (index : Nat) : Option (Place × List Place) :=
  match s.places.filter (·.index == index) with
  | [p] => some (p, s.places.filter (·.index != index))
  | _ => none

/-- The place at the instruction has the registers of some state there, or the run is at one of the others. -/
theorem Paths.landed_fits {index : Nat} {p : Place} {others : List Place} (h : s.landed index = some (p, others))
    (fits : s.Fits vs course) :
    ∃ now, (∀ i < 32 + course.cells.length, Puts vs (p.row i) (held course.cells now i)) ∧
      (course.Here index now ∨ ∃ q ∈ others, Settles vs q.guard true) := by
  unfold Paths.landed at h
  split at h
  · rename_i hs
    cases h
    obtain ⟨q, hq, now, holds⟩ := fits.one
    by_cases hi : q.index = index
    · have mem : q ∈ s.places.filter (·.index == index) := List.mem_filter.2 ⟨hq, by simpa using hi⟩
      rw [hs] at mem
      cases List.mem_singleton.1 mem
      exact ⟨now, holds.row, .inl (hi ▸ holds.run rfl)⟩
    · have mem : p ∈ s.places.filter (·.index == index) := hs ▸ .head _
      obtain ⟨_, now, there⟩ := fits.sound.places p (List.mem_filter.1 mem).1
      exact ⟨now, there.row, .inr ⟨q, List.mem_filter.2 ⟨hq, by simpa using hi⟩, holds.guard⟩⟩
  · cases h

end Legs

/--
Follows one side from instruction `from'`, with its registers in the rows `row`, until all open places have their
turns behind the last instruction. The first place goes on at `turn`. The result is the place at `stop`, and the
others.
-/
def Paths.leg (code : List Encoded) (head from' stop turn limit : Nat) (row : Rows) (s : Paths) :
    Option (Place × List Place × Paths) :=
  if from' < code.length then
    match ({ s with places := [{ index := from', turn, guard := ⟨row 0, 0, false⟩, row }] } : Paths).legFollow code
        (lines code) emptyLayout (some (legOrder code head)) limit with
    | none => none
    | some s => (s.landed stop).map fun (p, others) => (p, others, s)
  else none

theorem Paths.leg_holds {code : List Encoded} {parts : List Region} {head from' stop turn limit : Nat} {row : Rows}
    {s s' : Paths} {vs : List Word} {course' : Course} {start l : RV32.State} {p : Place} {others : List Place}
    (sound : s.Sound vs course') (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i))
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read l.regs i))
    (h : s.leg code head from' stop turn limit row = some (p, others, s')) :
    ∃ vs' now, from' < code.length ∧ vs <+: vs' ∧ s'.Sound vs' (Course.leg code parts from' l) ∧
      (∀ i : Reg, Puts vs' (p.row i.toNat) (read now.regs i)) ∧
      ((Course.leg code parts from' l).Here stop now ∨ ∃ q ∈ others, Settles vs' q.guard true) := by
  unfold Paths.leg at h
  split at h
  · rename_i inside
    split at h
    · cases h
    · rename_i s1 hs
      obtain ⟨⟨p', others'⟩, hl, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      have here : Place.Holds { index := from', turn, guard := ⟨row 0, 0, false⟩, row } vs
          (Course.leg code parts from' l) true l := by
        refine ⟨fun _ => ⟨rfl, fun h => absurd inside (by simp only at h; omega), fun _ => .refl⟩,
          ⟨Nat.zero_lt_succ _, fun rows hr => ?_⟩, holds_rows regs (fun _ _ _ h => by simp [Course.leg] at h)⟩
        have z : rows (row 0) = 0#32 := by simpa [read_zero] using regs 0#5 rows hr
        simp [Lit.eval, z]
      have fits : Paths.Fits { s with places := [{ index := from', turn, guard := ⟨row 0, 0, false⟩, row }] } vs
          (Course.leg code parts from' l) :=
        ⟨⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
          fun q hq => by cases List.mem_singleton.1 hq; exact ⟨true, l, here⟩⟩, ⟨_, .head _, l, here⟩⟩
      have empty : Layout.Holds emptyLayout parts start.regs [] :=
        ⟨rfl, fun slot hs => absurd hs Index.not_mem_empty⟩
      obtain ⟨vs1, le1, fits1⟩ := Paths.legFollow_fits (Course.leg_follows code parts from' l) fits
        ⟨began, empty⟩ hs
      obtain ⟨now, prow, there⟩ := Paths.landed_fits hl fits1
      refine ⟨vs1, now, inside, le1, fits1.sound, fun i => ?_, there⟩
      exact held_reg [] now i ▸ prow i.toNat (by simp [Course.leg, i.isLt])
  · cases h

/-! ## The clauses for one round -/

/-- Paths with no place yet, from the rows of `t`. -/
def Paths.ofState (t : State) : Paths :=
  { places := [], next := t.next, families := t.families, known := t.known, results := t.results, sums := t.sums
    facts := .empty }

theorem Paths.ofState_sound {t : State} {vs : List Word} {r : Regs} {course : Course} (next : t.next = vs.length)
    (fits : ∀ rows, Starts vs rows → t.Fits rows r) : (Paths.ofState t).Sound vs course :=
  ⟨next, fun rows hr => (fits rows hr).families, fun rows hr => (fits rows hr).known,
    fun rows hr => (fits rows hr).results, fun rows hr => (fits rows hr).sums, by simp [Paths.ofState],
    by simp [Paths.ofState]⟩

/-- The row with what fact `j` says a register holds after the round, if it says that. -/
def Paths.factRow (st : Statement) (base : Rows) (k : Nat) (s : Paths) (j : Nat) : Option (Nat × Paths) :=
  match st.facts[j]? with
  | some (.linear _ _ v) =>
    match ofLinear v with
    | some e => s.expr base k e
    | none => none
  | _ => some (base 0, s)

/-- The rows that hold the same if fact `j` holds. -/
def checkFact (st : Statement) (base a b : Nat → Nat) (zs : List Nat) (j : Nat) : Nat × Nat :=
  match st.facts[j]? with
  | some (.linear right reg _) => ((if right then b else a) reg.toNat, zs.getD j 0)
  | some (.same x y) => (a x.toNat, b y.toNat)
  | none => (base 0, base 0)

/-- The rows that hold the same if register `i` is as at the start, unless it is written. -/
def checkFrame (written : List Reg) (base a : Nat → Nat) (i : Nat) : Nat × Nat :=
  if written.any (·.toNat == i) then (base 0, base 0) else (a i, base i)

/--
The pairs of rows that hold the same if the statement holds after the round: for each fact, and for each register
that a side does not write. The registers of the sides are in the rows `a` and `b`, those at the start in `base`,
and `zs` has the row for each fact that says what a register holds.
-/
def checks (st : Statement) (base a b : Nat → Nat) (zs : List Nat) : List (Nat × Nat) :=
  (List.range st.facts.length).map (checkFact st base a b zs) ++
    (List.range 32).map (checkFrame st.leftWritten base a) ++
    (List.range 32).map (checkFrame st.rightWritten base b)

/-- What fact `j` says a register holds, if it says that. -/
def factValue (st : Statement) (start : Regs) (k : Word) (j : Nat) : Word :=
  match st.facts[j]? with
  | some (.linear _ _ v) => v.eval start k
  | _ => 0#32

/--
What contradicts itself if the pairs of rows of `checks` hold the same, and none of the literals `others` is true.
-/
def checkProblem (st : Statement) (base a b : Nat → Nat) (zs : List Nat) (others : List Lit) (next : Nat)
    (families : List Family) (known : List Known) : Problem :=
  let pairs := checks st base a b zs
  compare pairs.length (fun _ => true) others (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2)
    next families known

theorem puts_getD {vs : List Word} {x : Nat} {v : Word} (h : Puts vs x v) : Puts vs x (vs.getD x 0#32) := by
  rw [h _ (starts_getD vs)]
  exact h

/-- What a contradiction means for pairs of rows: none of `others` is true, and each pair holds the same. -/
theorem pairs_same {pairs : List (Nat × Nat)} {others : List Lit} {next : Nat} {families : List Family}
    {known : List Known} {vs : List Word}
    (contradiction : ∀ rows,
      (∀ f ∈ (compare pairs.length (fun _ => true) others (fun i => (pairs.getD i (0, 0)).1)
        (fun i => (pairs.getD i (0, 0)).2) next families known).families, f.Holds rows) →
      (∀ k ∈ (compare pairs.length (fun _ => true) others (fun i => (pairs.getD i (0, 0)).1)
        (fun i => (pairs.getD i (0, 0)).2) next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (all : ∀ x ∈ pairs, (∃ v, Puts vs x.1 v) ∧ ∃ w, Puts vs x.2 w) :
    (∀ l ∈ others, ¬ Settles vs l true) ∧ ∀ x ∈ pairs, ∀ v w, Puts vs x.1 v → Puts vs x.2 w → v = w := by
  have at' (i : Nat) (hi : i < pairs.length) : pairs.getD i (0, 0) ∈ pairs := by
    simp [List.getD, hi]
  obtain ⟨none, same⟩ := compare_same contradiction hnext hfamilies hknown
    (va := fun i => vs.getD (pairs.getD i (0, 0)).1 0#32) (vb := fun i => vs.getD (pairs.getD i (0, 0)).2 0#32)
    (fun i hi => let ⟨v, h⟩ := (all _ (at' i hi)).1; puts_getD h)
    (fun i hi => let ⟨w, h⟩ := (all _ (at' i hi)).2; puts_getD h)
  refine ⟨none, fun x hx v w hv hw => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := same i hi rfl
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  rw [← hv _ (starts_getD vs), ← hw _ (starts_getD vs)]
  exact this

/-- A register that is not in the list. -/
theorem any_toNat {written : List Reg} {x : Reg} (h : x ∉ written) : ¬ written.any (·.toNat == x.toNat) = true := by
  intro found
  obtain ⟨y, hy, e⟩ := List.any_eq_true.1 found
  exact h (BitVec.eq_of_toNat_eq (by simpa using e) ▸ hy)

theorem Paths.factRows_holds {st : Statement} {base : Rows} {kRow : Nat} {s s' : Paths} {vs : List Word}
    {course : Course} {start : Regs} {kv : Word} {zs : List Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i)) (hk : Puts vs kRow kv)
    (h : s.rowsBy (Paths.factRow st base kRow) (List.range st.facts.length) = some (zs, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧
      ∀ j < st.facts.length, Puts vs' (zs.getD j 0) (factValue st start kv j) := by
  obtain ⟨vs', le, sound', -, -, rows⟩ := Paths.rowsBy_holds (val := factValue st start kv) (first := vs)
    (places := List.range st.facts.length)
    (fun s s' vs1 j z _ le1 sound1 h => by
      have zero := (regs 0#5).mono le1
      rw [read_zero] at zero
      cases found : st.facts[j]? with
      | none =>
        simp only [Paths.factRow, found, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨vs1, List.prefix_rfl, sound1, rfl, by simpa [factValue, found] using zero⟩
      | some f =>
        cases f with
        | same x y =>
          simp only [Paths.factRow, found, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨vs1, List.prefix_rfl, sound1, rfl, by simpa [factValue, found] using zero⟩
        | linear right reg v =>
          cases he : ofLinear v with
          | none => simp [Paths.factRow, found, he] at h
          | some e =>
            simp only [Paths.factRow, found, he] at h
            obtain ⟨vs2, le2, sound2, same, hz⟩ :=
              Paths.expr_holds e sound1 (fun i => (regs i).mono le1) (hk.mono le1) h
            refine ⟨vs2, le2, sound2, same, ?_⟩
            simp only [factValue, found]
            rw [← ofLinear_eval he]
            exact hz)
    (fun i hi => hi) List.prefix_rfl sound h
  refine ⟨vs', le, sound', fun j hj => ?_⟩
  have := rows j (by simpa using hj)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_range hj] using this

/-- What a contradiction means for the pairs of `checks`: the facts hold, and so do the frames. -/
theorem checks_hold {st : Statement} {base a b : Nat → Nat} {zs : List Nat} {others : List Lit} {next : Nat}
    {families : List Family} {known : List Known} {vs : List Word} {start l r : Regs} {kv : Word}
    (contradiction : ∀ rows,
      (∀ f ∈ (checkProblem st base a b zs others next families known).families, f.Holds rows) →
      (∀ k ∈ (checkProblem st base a b zs others next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (rowA : ∀ i < 32, Puts vs (a i) (read l (.ofNat 5 i))) (rowB : ∀ i < 32, Puts vs (b i) (read r (.ofNat 5 i)))
    (rowBase : ∀ i < 32, Puts vs (base i) (read start (.ofNat 5 i)))
    (rowZ : ∀ j < st.facts.length, Puts vs (zs.getD j 0) (factValue st start kv j)) :
    (∀ g ∈ others, ¬ Settles vs g true) ∧ (∀ f ∈ st.facts, f.Holds start kv l r = true) ∧
      (∀ x, x ∉ st.leftWritten → read l x = read start x) ∧
      (∀ x, x ∉ st.rightWritten → read r x = read start x) := by
  have zero : ∃ v, Puts vs (base 0) v := ⟨_, rowBase 0 (by decide)⟩
  obtain ⟨none, same⟩ := pairs_same (pairs := checks st base a b zs) contradiction hnext hfamilies hknown
    (fun x hx => by
      simp only [checks, List.mem_append, List.mem_map, List.mem_range] at hx
      rcases hx with (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · unfold checkFact
        split
        · rename_i right reg v _
          refine ⟨?_, _, rowZ j hj⟩
          cases right
          · exact ⟨_, by simpa using rowA reg.toNat reg.isLt⟩
          · exact ⟨_, by simpa using rowB reg.toNat reg.isLt⟩
        · rename_i x y _
          exact ⟨⟨_, rowA x.toNat x.isLt⟩, ⟨_, rowB y.toNat y.isLt⟩⟩
        · exact ⟨zero, zero⟩
      · unfold checkFrame
        split
        · exact ⟨zero, zero⟩
        · exact ⟨⟨_, rowA i hi⟩, ⟨_, rowBase i hi⟩⟩
      · unfold checkFrame
        split
        · exact ⟨zero, zero⟩
        · exact ⟨⟨_, rowB i hi⟩, ⟨_, rowBase i hi⟩⟩)
  refine ⟨none, fun f hf => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, found⟩ := List.mem_iff_getElem?.1 hf
    have hj : j < st.facts.length := (List.getElem?_eq_some_iff.1 found).1
    have mem : checkFact st base a b zs j ∈ checks st base a b zs :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    unfold checkFact at mem
    rw [found] at mem
    have hz := rowZ j hj
    simp only [factValue, found] at hz
    cases f with
    | linear right reg v =>
      cases right
      · have := same _ mem _ _ (by simpa using rowA reg.toNat reg.isLt) hz
        simp [InStep.Fact.Holds, this]
      · have := same _ mem _ _ (by simpa using rowB reg.toNat reg.isLt) hz
        simp [InStep.Fact.Holds, this]
    | same x y =>
      have := same _ mem _ _ (by simpa using rowA x.toNat x.isLt) (by simpa using rowB y.toNat y.isLt)
      simp [InStep.Fact.Holds, this]
  · have mem : checkFrame st.leftWritten base a x.toNat ∈ checks st base a b zs :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.isLt, rfl⟩))
    unfold checkFrame at mem
    rw [ite_eq_right_of_eq_false _ _ (eq_false (any_toNat hx))] at mem
    simpa using same _ mem _ _ (rowA x.toNat x.isLt) (rowBase x.toNat x.isLt)
  · have mem : checkFrame st.rightWritten base b x.toNat ∈ checks st base a b zs :=
      List.mem_append_right _ (List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.isLt, rfl⟩)
    unfold checkFrame at mem
    rw [ite_eq_right_of_eq_false _ _ (eq_false (any_toNat hx))] at mem
    simpa using same _ mem _ _ (rowB x.toNat x.isLt) (rowBase x.toNat x.isLt)

/-! ## One round -/

/--
What contradicts itself if the statement holds again after one round from the start of both loops. The rows
start with the registers at the start of the code, and a row for the rounds done so far, fewer than all. The
registers of both sides at the start of the round are in rows that the statement gives. Both sides go once
around their loop, in at most `limit` steps.
-/
def roundProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  let kRow := s.fresh.1
  match s.fresh.2.calc base .sltu kRow (base st.rounds.toNat) with
  | none => none
  | some (below, s) =>
    match (s.knowing below 1#32).side st false base kRow (fun _ => 0) with
    | none => none
    | some (lzs, s) =>
      match s.side st true base kRow (Rows.of lzs) with
      | none => none
      | some (rzs, s) =>
        match s.leg c.left leftHead leftHead leftHead 0 limit (Rows.of lzs) with
        | none => none
        | some (p, lefts, s) =>
          match s.leg c.right rightHead rightHead rightHead 0 limit (Rows.of rzs) with
          | none => none
          | some (q, rights, s) =>
            match s.expr base kRow (.op .add .rounds (.const 1#32)) with
            | none => none
            | some (k1, s) =>
              match s.rowsBy (Paths.factRow st base k1) (List.range st.facts.length) with
              | none => none
              | some (zs, s) =>
                some (checkProblem st base p.row q.row zs ((lefts ++ rights).map (·.guard)) s.next s.families
                  s.known)

/--
If the empty clause follows from the clauses for a round, then the statement comes back after one round of both
loops, for every input that meets the conditions of the claim.
-/
theorem round_of_derived (c : Claim) (st : Statement) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (roundProblem c st leftHead rightHead limit) room)
      (knownFalse (roundProblem c st leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (s : RV32.State) (hr : ∀ cond ∈ c.assume, cond.Holds s.regs) (n : Nat)
    (l r : RV32.State) (holds : st.Holds s (n + 1) l r) :
    ∃ l' r', Reaches c.left (c.parts s.regs) leftHead l leftHead l' ∧
      Reaches c.right (c.parts s.regs) rightHead r rightHead r' ∧ st.Holds s n l' r' := by
  obtain ⟨k, hk, lmem, rmem, facts, lframe, rframe⟩ := holds
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  -- the rows at the start: the registers, and what the conditions need
  obtain ⟨first, next, places, began⟩ := start_rows (width := 32) (bytes := [])
    (holds := fun i => read s.regs (.ofNat 5 i)) hr (Nat.le_refl _) (fun i => by simp) (by simp)
  have regs (i : Reg) : Puts first ((start 32 c.assume).row i.toNat) (read s.regs i) := by
    rw [start_row i.isLt]
    simpa using places i.toNat i.isLt
  have own (i : Reg) : Puts first i.toNat (read s.regs i) := by simpa using places i.toNat i.isLt
  let course : Course := ⟨[], fun _ _ => True⟩
  have sound0 : (Paths.ofState (start 32 c.assume)).Sound first course := Paths.ofState_sound next began
  obtain ⟨sound1, -, hkrow⟩ := Paths.fresh_holds sound0 k
  have le1 : first <+: first ++ [k] := List.prefix_append ..
  unfold roundProblem at hp
  simp only at hp
  split at hp
  · cases hp
  rename_i below s2 hcalc
  obtain ⟨vs2, le2, sound2, -, hbelow⟩ := Paths.calc_holds sound1 (fun i => (regs i).mono le1) hkrow
    ((regs st.rounds).mono le1) hcalc
  have lt : k.ult (read s.regs st.rounds) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    omega
  have sound3 := Paths.knowing_holds sound2 (w := 1#32) (by simpa [Op.eval, lt] using hbelow)
  have up1 := le1.trans le2
  split at hp
  · cases hp
  rename_i lzs s4 hlside
  obtain ⟨vs4, le4, sound4, -, lrows⟩ := Paths.side_holds (right := false) (l := l.regs) (r := r.regs) facts
    (by simpa using lframe) (fun i => (regs i).mono up1) (hkrow.mono le2) (fun h => absurd h (by simp)) sound3 hlside
  simp only [Bool.false_eq_true, ite_false] at lrows
  have up2 := up1.trans le4
  split at hp
  · cases hp
  rename_i rzs s5 hrside
  obtain ⟨vs5, le5, sound5, -, rrows⟩ := Paths.side_holds (right := true) (l := l.regs) (r := r.regs) facts
    (by simpa using rframe) (fun i => (regs i).mono up2) (hkrow.mono (le2.trans le4)) (fun _ => lrows) sound4
    hrside
  simp only [ite_true] at rrows
  have up3 := up2.trans le5
  split at hp
  · cases hp
  rename_i p lefts s6 hlleg
  obtain ⟨vs6, nowL, insideL, le6, sound6, prow, thereL⟩ := Paths.leg_holds (parts := c.parts s.regs) (start := s)
    sound5 (fun i => (own i).mono up3) (fun i => (lrows i).mono le5) hlleg
  have up4 := up3.trans le6
  split at hp
  · cases hp
  rename_i q rights s7 hrleg
  obtain ⟨vs7, nowR, insideR, le7, sound7, qrow, thereR⟩ := Paths.leg_holds (parts := c.parts s.regs) (start := s)
    sound6 (fun i => (own i).mono up4) (fun i => (rrows i).mono le6) hrleg
  have up5 := up4.trans le7
  split at hp
  · cases hp
  rename_i k1 s8 hexpr
  obtain ⟨vs8, le8, sound8, -, hk1⟩ := Paths.expr_holds (.op .add .rounds (.const 1#32)) sound7
    (fun i => (regs i).mono up5) (hkrow.mono (le2.trans (le4.trans (le5.trans (le6.trans le7))))) hexpr
  simp only [Expr.eval, Op.eval] at hk1
  have up6 := up5.trans le8
  split at hp
  · cases hp
  rename_i zs s9 hrows
  obtain ⟨vs9, le9, sound9, zrows⟩ := Paths.factRows_holds sound8 (fun i => (regs i).mono up6) hk1 hrows
  have up7 := up6.trans le9
  cases hp
  -- what the contradiction says
  obtain ⟨none, facts', lframe', rframe'⟩ := checks_hold (l := nowL.regs) (r := nowR.regs) contradiction
    sound9.next sound9.families sound9.known
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (prow (.ofNat 5 i)).mono (le7.trans (le8.trans le9)))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (qrow (.ofNat 5 i)).mono (le8.trans le9))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (regs (.ofNat 5 i)).mono up7) zrows
  have hereL : (Course.leg c.left (c.parts s.regs) leftHead l).Here leftHead nowL := by
    rcases thereL with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd (settles.mono (le7.trans (le8.trans le9)))
        (none _ (List.mem_map_of_mem (List.mem_append_left _ hg)))
  have hereR : (Course.leg c.right (c.parts s.regs) rightHead r).Here rightHead nowR := by
    rcases thereR with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd (settles.mono (le8.trans le9)) (none _ (List.mem_map_of_mem (List.mem_append_right _ hg)))
  refine ⟨nowL, nowR, hereL.2.2 insideL, hereR.2.2 insideR, k + 1#32, ?_, hereL.1.trans lmem, hereR.1.trans rmem,
    facts', lframe', rframe'⟩
  have := (read s.regs st.rounds).isLt
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
  simp
  omega

/-! ## Up to the loops -/

/--
What contradicts itself if the statement holds when both sides first get to the start of their loops, with no
round done. A side whose loop starts with the first instruction is there at once.
-/
def startProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  if leftHead < c.left.length ∧ rightHead < c.right.length then
    match s.leg c.left leftHead 0 leftHead (if leftHead = 0 then c.left.length + 2 else 0) limit base with
    | none => none
    | some (p, lefts, s) =>
      match s.leg c.right rightHead 0 rightHead (if rightHead = 0 then c.right.length + 2 else 0) limit base with
      | none => none
      | some (q, rights, s) =>
        match s.rowsBy (Paths.factRow st base (base 0)) (List.range st.facts.length) with
        | none => none
        | some (zs, s) =>
          some (checkProblem st base p.row q.row zs ((lefts ++ rights).map (·.guard)) s.next s.families s.known)
  else none

/-- The rows at the start of the code, for an input that meets the conditions. -/
theorem start_regs {assume : List Cond} {s : RV32.State} (hr : ∀ cond ∈ assume, cond.Holds s.regs) :
    ∃ first, (Paths.ofState (start 32 assume)).Sound first ⟨[], fun _ _ => True⟩ ∧
      (∀ i : Reg, Puts first ((start 32 assume).row i.toNat) (read s.regs i)) ∧
      ∀ i : Reg, Puts first i.toNat (read s.regs i) := by
  obtain ⟨first, next, places, began⟩ := start_rows (width := 32) (bytes := [])
    (holds := fun i => read s.regs (.ofNat 5 i)) hr (Nat.le_refl _) (fun i => by simp) (by simp)
  refine ⟨first, Paths.ofState_sound next began, fun i => ?_, fun i => by simpa using places i.toNat i.isLt⟩
  rw [start_row i.isLt]
  simpa using places i.toNat i.isLt

/--
If the empty clause follows from the clauses for the start, then both sides get to the start of their loops, and
the statement holds there with all rounds still to go.
-/
theorem start_of_derived (c : Claim) (st : Statement) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (startProblem c st leftHead rightHead limit) room)
      (knownFalse (startProblem c st leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (s : RV32.State) (hr : ∀ cond ∈ c.assume, cond.Holds s.regs) :
    ∃ l r, Reaches c.left (c.parts s.regs) 0 s leftHead l ∧ Reaches c.right (c.parts s.regs) 0 s rightHead r ∧
      st.Holds s (read s.regs st.rounds).toNat l r := by
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
  unfold startProblem at hp
  simp only at hp
  split at hp
  case isFalse => cases hp
  rename_i heads
  split at hp
  · cases hp
  rename_i p lefts s1 hlleg
  obtain ⟨vs1, nowL, insideL, le1, sound1, prow, thereL⟩ := Paths.leg_holds (parts := c.parts s.regs) (start := s)
    sound0 own regs hlleg
  split at hp
  · cases hp
  rename_i q rights s2 hrleg
  obtain ⟨vs2, nowR, insideR, le2, sound2, qrow, thereR⟩ := Paths.leg_holds (parts := c.parts s.regs) (start := s)
    sound1 (fun i => (own i).mono le1) (fun i => (regs i).mono le1) hrleg
  have up2 := le1.trans le2
  split at hp
  · cases hp
  rename_i zs s3 hrows
  obtain ⟨vs3, le3, sound3, zrows⟩ := Paths.factRows_holds (kv := 0#32) sound2 (fun i => (regs i).mono up2)
    (by simpa [read_zero] using (regs 0#5).mono up2) hrows
  have up3 := up2.trans le3
  cases hp
  obtain ⟨none, facts, lframe, rframe⟩ := checks_hold (l := nowL.regs) (r := nowR.regs) contradiction
    sound3.next sound3.families sound3.known
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (prow (.ofNat 5 i)).mono (le2.trans le3))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (qrow (.ofNat 5 i)).mono le3)
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (regs (.ofNat 5 i)).mono up3) zrows
  have hereL : (Course.leg c.left (c.parts s.regs) 0 s).Here leftHead nowL := by
    rcases thereL with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd (settles.mono (le2.trans le3)) (none _ (List.mem_map_of_mem (List.mem_append_left _ hg)))
  have hereR : (Course.leg c.right (c.parts s.regs) 0 s).Here rightHead nowR := by
    rcases thereR with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd (settles.mono le3) (none _ (List.mem_map_of_mem (List.mem_append_right _ hg)))
  refine ⟨nowL, nowR, hereL.2.2 heads.1, hereR.2.2 heads.2, 0#32, by simp, hereL.1, hereR.1, facts, lframe, rframe⟩

/-! ## After the loops -/

/--
What contradicts itself if both sides return with the same from the start of their loops, with all rounds done
and the statement holding there.
-/
def finishProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  let kRow := base st.rounds.toNat
  match s.side st false base kRow (fun _ => 0) with
  | none => none
  | some (lzs, s) =>
    match s.side st true base kRow (Rows.of lzs) with
    | none => none
    | some (rzs, s) =>
      match s.leg c.left leftHead leftHead c.left.length 0 limit (Rows.of lzs) with
      | none => none
      | some (p, lefts, s) =>
        match s.leg c.right rightHead rightHead c.right.length 0 limit (Rows.of rzs) with
        | none => none
        | some (q, rights, s) =>
          some (compare 32 (counts c []) ((lefts ++ rights).map (·.guard)) p.row q.row s.next s.families s.known)

/--
If the empty clause follows from the clauses for the finish, then both sides return from the start of their loops
with the same, once the statement holds with no round to go.
-/
theorem finish_of_derived (c : Claim) (st : Statement) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (finishProblem c st leftHead rightHead limit) room)
      (knownFalse (finishProblem c st leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (s : RV32.State) (hr : ∀ cond ∈ c.assume, cond.Holds s.regs)
    (l r : RV32.State) (holds : st.Holds s 0 l r) :
    ∃ a b, Returns c.left (c.parts s.regs) a leftHead l ∧ Returns c.right (c.parts s.regs) b rightHead r ∧
      c.Agree s.regs a b := by
  obtain ⟨k, hk, lmem, rmem, facts, lframe, rframe⟩ := holds
  have hk : k = read s.regs st.rounds := BitVec.eq_of_toNat_eq (by simpa using hk)
  subst hk
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
  unfold finishProblem at hp
  simp only at hp
  split at hp
  · cases hp
  rename_i lzs s1 hlside
  obtain ⟨vs1, le1, sound1, -, lrows⟩ := Paths.side_holds (right := false) (l := l.regs) (r := r.regs) facts
    (by simpa using lframe) regs (regs st.rounds) (fun h => absurd h (by simp)) sound0 hlside
  simp only [Bool.false_eq_true, ite_false] at lrows
  split at hp
  · cases hp
  rename_i rzs s2 hrside
  obtain ⟨vs2, le2, sound2, -, rrows⟩ := Paths.side_holds (right := true) (l := l.regs) (r := r.regs) facts
    (by simpa using rframe) (fun i => (regs i).mono le1) ((regs st.rounds).mono le1) (fun _ => lrows) sound1
    hrside
  simp only [ite_true] at rrows
  have up2 := le1.trans le2
  split at hp
  · cases hp
  rename_i p lefts s3 hlleg
  obtain ⟨vs3, nowL, -, le3, sound3, prow, thereL⟩ := Paths.leg_holds (parts := c.parts s.regs) (start := s)
    sound2 (fun i => (own i).mono up2) (fun i => (lrows i).mono le2) hlleg
  split at hp
  · cases hp
  rename_i q rights s4 hrleg
  obtain ⟨vs4, nowR, -, le4, sound4, qrow, thereR⟩ := Paths.leg_holds (parts := c.parts s.regs) (start := s)
    sound3 (fun i => (own i).mono (up2.trans le3)) (fun i => (rrows i).mono le3) hrleg
  cases hp
  obtain ⟨returned, same⟩ := compare_same contradiction sound4.next sound4.families sound4.known
    (va := fun i => read nowL.regs (.ofNat 5 i)) (vb := fun i => read nowR.regs (.ofNat 5 i))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (prow (.ofNat 5 i)).mono le4)
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using qrow (.ofNat 5 i))
  have hereL : (Course.leg c.left (c.parts s.regs) leftHead l).Here c.left.length nowL := by
    rcases thereL with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd (settles.mono le4) (returned _ (List.mem_map_of_mem (List.mem_append_left _ hg)))
  have hereR : (Course.leg c.right (c.parts s.regs) rightHead r).Here c.right.length nowR := by
    rcases thereR with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd settles (returned _ (List.mem_map_of_mem (List.mem_append_right _ hg)))
  have equal (i : Reg) (hi : i = 1#5 ∨ i ∉ c.mayDiffer) : read nowL.regs i = read nowR.regs i := by
    have := same i.toNat i.isLt (by
      simp only [counts, i.isLt, ite_true]
      rcases hi with rfl | hi
      · rfl
      · simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        exact .inr fun reg hreg he => hi (BitVec.eq_of_toNat_eq he ▸ hreg))
    simpa using this
  refine ⟨_, _, hereL.2.1 rfl, hereR.2.1 rfl, ?_, fun i hi => equal i (.inr hi), fun address _ => ?_⟩
  · simp only
    rw [equal 1#5 (.inl rfl)]
  · simp only
    rw [hereL.1, hereR.1, lmem, rmem]

/-! ## The whole proof -/

/--
The theorem behind a proof of two loops in step from three answers of the solver: for the start, for one round,
and for the finish. Each answer has its own room.
-/
theorem equivalent_of_rounds (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) (input : RV32.State)
    (allowed : c.Allows input) (startRoom roundRoom finishRoom : Nat)
    (first : Derived (clauses (startProblem c st leftHead rightHead limit) startRoom)
      (knownFalse (startProblem c st leftHead rightHead limit)))
    (hfirst : Nat.beq first.clause 0 = true)
    (round : Derived (clauses (roundProblem c st leftHead rightHead limit) roundRoom)
      (knownFalse (roundProblem c st leftHead rightHead limit)))
    (hround : Nat.beq round.clause 0 = true)
    (last : Derived (clauses (finishProblem c st leftHead rightHead limit) finishRoom)
      (knownFalse (finishProblem c st leftHead rightHead limit)))
    (hlast : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s allows => ?_⟩
  have hr := allows.1
  obtain ⟨l, r, toL, toR, holds⟩ := start_of_derived c st leftHead rightHead limit startRoom first hfirst s hr
  obtain ⟨a, b, ha, hb, agree⟩ := Returns.together (holds := fun n l r => st.Holds s n l r)
    (agree := c.Agree s.regs) (round_of_derived c st leftHead rightHead limit roundRoom round hround s hr)
    (finish_of_derived c st leftHead rightHead limit finishRoom last hlast s hr) _ l r holds
  exact ⟨a, b, Returns.of_reaches toL ha, Returns.of_reaches toR hb, agree⟩

end Matchmark.Prove.Sat
