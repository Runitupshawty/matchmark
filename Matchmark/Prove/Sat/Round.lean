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

A side whose loop is behind a check does not get to it if there is no round to do. Two problems take the place of the
one for the start then:

- for no round, the clauses say that there is none to do, both sides return without their loops, and they agree;
- for the first round, the clauses say that there is one, both sides go from the first instruction to where that round
  is done, and the statement holds there with `k = 1`.

If the statement names sums of words, each has a row of its own in a round, with nothing known about it, and the round
adds one word to it. Those words are like the ones that the code loads: the same address gives the same word.

Each problem also says that no run is anywhere else at the end, such as out of the loop in the middle of a round.

`equivalent_of_rounds` and `equivalent_of_rounds_behind_check` are the theorems behind such a proof. A statement that is wrong only leaves clauses without a
contradiction.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32
open InStep (Statement Linear Count Now)

/-! ## Values that the rows calculate -/

/-- A value from the registers at the start, `k`, the steps done, and the sums of the first and the last `k` words. -/
inductive Expr
  | reg (r : Reg)
  | count (c : Count)
  | const (w : Word)
  | op (o : Op) (a b : Expr)
  /-- `o` on `a` and a number in the instruction -/
  | imm (o : Op) (a : Expr) (w : Word)

def Expr.eval (s : Regs) (now : Now) : Expr → Word
  | .reg r => read s r
  | .count c => now c
  | .const w => w
  | .op o a b => o.eval (a.eval s now) (b.eval s now)
  | .imm o a w => o.eval (a.eval s now) w

/-- The power of two that a number is, below 32. -/
def powerOf (w : Word) : Option Nat := (List.range 32).find? fun j => BitVec.ofNat 32 (2 ^ j) == w

theorem powerOf_eq {w : Word} {j : Nat} (h : powerOf w = some j) : BitVec.ofNat 32 (2 ^ j) = w ∧ j < 32 := by
  unfold powerOf at h
  have found := List.find?_some h
  have mem := List.mem_of_find?_eq_some h
  simp only [beq_iff_eq, List.mem_range] at found mem
  exact ⟨found, mem⟩

/-- `e` times a number that is zero, a power of two, or a power of two below zero. -/
def times (f : Word) (e : Expr) : Option Expr :=
  if f = 0#32 then some (.const 0#32) else
  match powerOf f with
  | some j => some (.imm .sll e (.ofNat 32 j))
  | none =>
    match powerOf (0#32 - f) with
    | some j => some (.op .sub (.const 0#32) (.imm .sll e (.ofNat 32 j)))
    | none => none

/-- An amount below 32 is the same after the mask that shifts take. -/
theorem amount_eq {j : Nat} (hj : j < 32) : (BitVec.ofNat 32 j &&& 31#32) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have : j % 4294967296 = j := Nat.mod_eq_of_lt (by omega)
  rw [this]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 5) (by omega)

theorem shift_eval (x : Word) {j : Nat} (hj : j < 32) : Op.eval .sll x (.ofNat 32 j) = BitVec.ofNat 32 (2 ^ j) * x := by
  simp only [Op.eval, amount_eq hj]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt (show j < 4294967296 by omega)]
  rw [Nat.mul_comm]

theorem times_eval {f : Word} {e e' : Expr} (h : times f e = some e') (s : Regs) (now : Now) :
    e'.eval s now = f * e.eval s now := by
  unfold times at h
  split at h
  · rename_i zero
    cases h
    simp [Expr.eval, zero]
  split at h
  · rename_i j hj
    cases h
    obtain ⟨rfl, lt⟩ := powerOf_eq hj
    exact shift_eval _ lt
  · split at h
    · rename_i j hj
      cases h
      obtain ⟨eq, lt⟩ := powerOf_eq hj
      have := shift_eval (e.eval s now) lt
      simp only [Expr.eval, Op.eval] at this ⊢
      rw [this, eq]
      simp [BitVec.sub_eq_add_neg, BitVec.neg_mul]
    · cases h

/-- `sum` and `e` times a number, if the number is as for `times`. Zero adds nothing. -/
def plus (sum : Expr) (f : Word) (e : Expr) : Option Expr :=
  if f = 0#32 then some sum else (times f e).map (.op .add sum)

theorem plus_eval {sum : Expr} {f : Word} {e e' : Expr} (h : plus sum f e = some e') (s : Regs) (now : Now) :
    e'.eval s now = sum.eval s now + f * e.eval s now := by
  unfold plus at h
  split at h
  · rename_i zero
    cases h
    simp [zero]
  · obtain ⟨term, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Expr.eval, Op.eval, times_eval ht]

/-- A value of `InStep` as such an expression, if each factor is zero, a power of two, or a power of two below zero. -/
def ofLinear (v : Linear) : Option Expr := do
  let sum ← v.terms.foldlM (fun sum (factor, reg) => (times factor (.reg reg)).map (.op .add sum)) (.const 0#32)
  let sum ← plus (.op .add sum (.const v.constant)) v.perRound (.count .done)
  let sum ← plus sum v.forward (.count .forward)
  plus sum v.backward (.count .backward)

theorem ofLinear_eval {v : Linear} {e : Expr} (h : ofLinear v = some e) (s : Regs) (now : Now) :
    e.eval s now = v.eval s now := by
  have terms (ts : List (Word × Reg)) (start : Expr) (sum : Expr)
      (h : ts.foldlM (fun sum (factor, reg) => (times factor (.reg reg)).map (.op .add sum)) start = some sum) :
      sum.eval s now = ts.foldl (fun sum (factor, reg) => sum + factor * read s reg) (start.eval s now) := by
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
  obtain ⟨sum, hs, one, h1, two, h2, h⟩ := h
  simp only [plus_eval h, plus_eval h2, plus_eval h1, Expr.eval, Op.eval, terms _ _ _ hs, Linear.eval]

/-! ## Rows for values -/

/-- Registers 1 and 2 in rows `x` and `y`, the others as in `base`. -/
def twoRows (base : Rows) (x y : Nat) : Rows := setRow (setRow base 1#5 x) 2#5 y

/-- A row with the result of `o` on the numbers in rows `x` and `y`. `base` has the registers at the start. -/
def Paths.calc (s : Paths) (base : Rows) (o : Op) (x y : Nat) : Option (Nat × Paths) :=
  (Sat.step (s.state (twoRows base x y)) (.reg o 3#5 1#5 2#5)).map fun t => (t.row 3, s.having t)

/-- A row with the result of `o` on the number in row `x` and `w`. `base` has the registers at the start. -/
def Paths.calcImm (s : Paths) (base : Rows) (o : Op) (x : Nat) (w : Word) : Option (Nat × Paths) :=
  (Sat.step (s.state (setRow base 1#5 x)) (.imm o 3#5 1#5 w)).map fun t => (t.row 3, s.having t)

/-- A row with this number. -/
def Paths.numberRow (s : Paths) (base : Rows) (w : Word) : Option (Nat × Paths) :=
  (Sat.step (s.state base) (.lui 3#5 w)).map fun t => (t.row 3, s.having t)

/-- A row with the value of `e`, with each number of `Now` in the row that `k` gives. -/
def Paths.expr (s : Paths) (base : Rows) (k : Count → Nat) : Expr → Option (Nat × Paths)
  | .reg r => some (base r.toNat, s)
  | .count c => some (k c, s)
  | .const w => s.numberRow base w
  | .op o a b =>
    match s.expr base k a with
    | none => none
    | some (x, s) =>
      match s.expr base k b with
      | none => none
      | some (y, s) => s.calc base o x y
  | .imm o a w =>
    match s.expr base k a with
    | none => none
    | some (x, s) => s.calcImm base o x w

/-- A new row, about which there are no clauses. -/
def Paths.fresh (s : Paths) : Nat × Paths := (s.next, { s with next := s.next + 1 })

/-- Row `z` holds `w`. -/
def Paths.knowing (s : Paths) (z : Nat) (w : Word) : Paths := { s with known := .value z w :: s.known }

/-- Row `z` holds a multiple of `n`. -/
def Paths.multiple (s : Paths) (z n : Nat) : Paths := { s with known := .multiple z n :: s.known }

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

theorem Paths.calcImm_holds {base : Rows} {r : Regs} {o : Op} {x z : Nat} {a w : Word} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hx : Puts vs x a)
    (h : s.calcImm base o x w = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (o.eval a w) := by
  unfold Paths.calcImm at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have one (i : Reg) : Puts vs (setRow base 1#5 x i.toNat) (read (write r 1#5 a) i) :=
    fun rows hr => setRow_fits (fun i => regs i rows hr) (hx rows hr) i
  have ⟨sound', fits⟩ := Paths.having_holds sound one ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.numberRow_holds {base : Rows} {r : Regs} {w : Word} {z : Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (h : s.numberRow base w = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z w := by
  unfold Paths.numberRow at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have ⟨sound', fits⟩ := Paths.having_holds sound regs ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.expr_holds {base : Rows} {r : Regs} {k : Count → Nat} {z : Nat} {now : Now} (e : Expr)
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hk : ∀ c, Puts vs (k c) (now c))
    (h : s.expr base k e = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (e.eval r now) := by
  induction e generalizing s vs z s' with
  | reg i =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, regs i⟩
  | count c =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, hk c⟩
  | const w => exact numberRow_holds sound regs h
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
          ihb sound1 (fun i => (regs i).mono le1) (fun c => (hk c).mono le1) hb
        obtain ⟨vs3, le3, sound3, places3, hz⟩ :=
          calc_holds sound2 (fun i => (regs i).mono (le1.trans le2)) (hx.mono le2) hy h
        exact ⟨vs3, le1.trans (le2.trans le3), sound3, places3.trans (places2.trans places1), hz⟩
  | imm o a w iha =>
    simp only [Paths.expr] at h
    split at h
    · cases h
    · rename_i x s1 ha
      obtain ⟨vs1, le1, sound1, places1, hx⟩ := iha sound regs hk ha
      obtain ⟨vs2, le2, sound2, places2, hz⟩ := calcImm_holds sound1 (fun i => (regs i).mono le1) hx h
      exact ⟨vs2, le1.trans le2, sound2, places2.trans places1, hz⟩

theorem Paths.multiple_holds {z n : Nat} {w : Word} (sound : s.Sound vs course) (hz : Puts vs z w)
    (h : w.toNat % n = 0) : (s.multiple z n).Sound vs course := by
  have := sound.more (more := []) (fs := []) (ks := [.multiple z n]) (sums := s.sums) (facts := s.facts) (by simp)
    (fun rows hr k hk => by
      cases List.mem_singleton.1 hk
      exact Known.multiple_holds (by rwa [hz rows (by simpa using hr)]))
    (fun rows hr => sound.sums rows (by simpa using hr)) (fun d hd => .inr hd)
  simpa [Paths.multiple] using this

/-- `2 ^ j * k` shifted to the right by `j` is `k`. -/
theorem srl_scaled {j : Nat} {k v : Word} (hj : j < 32) (h : 2 ^ j * k.toNat = v.toNat) :
    Op.eval .srl v (.ofNat 32 j) = k := by
  apply BitVec.eq_of_toNat_eq
  simp only [Op.eval, amount_eq hj, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.shiftRight_eq_div_pow, ← h]
  exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)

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
The row for register `i` on one side, with each number of `Now` in the row that `k` gives. A register that the side
does not write is as at the start. One that the statement gives a value gets the rows that calculate it. On the right,
one that is the same as a register on the left gets its row from `left`. All others get a row of their own.
-/
def Paths.sideRow (st : Statement) (right : Bool) (written : List Reg) (base : Rows) (k : Count → Nat)
    (left : Nat → Nat) (s : Paths) (i : Nat) : Option (Nat × Paths) :=
  if written.any (·.toNat == i) then
    match st.facts.find? (about right i) with
    | some (.linear _ _ v) => (ofLinear v).bind (s.expr base k)
    | some (.same a _) => if right then some (left a.toNat, s) else some s.fresh
    | none => some s.fresh
  else some (base i, s)

/-- The rows of the registers on one side. -/
def Paths.side (st : Statement) (right : Bool) (base : Rows) (k : Count → Nat) (left : Nat → Nat)
    (s : Paths) :
    Option (List Nat × Paths) :=
  s.rowsBy (Paths.sideRow st right (if right then st.rightWritten else st.leftWritten) base k left) (List.range 32)

theorem not_written {written : List Reg} {i : Nat} (hi : i < 32) (h : ¬ written.any (·.toNat == i) = true) :
    BitVec.ofNat 5 i ∉ written := by
  intro mem
  refine h (List.any_eq_true.2 ⟨_, mem, ?_⟩)
  simp [Nat.mod_eq_of_lt hi]

theorem Paths.sideRow_holds {course : Course} {st : Statement} {right : Bool} {written : List Reg} {base : Rows}
    {k : Count → Nat} {left : Nat → Nat} {s s' : Paths} {vs : List Word} {start l r : Regs} {now : Now} {i z : Nat}
    (hi : i < 32) (facts : ∀ f ∈ st.facts, f.Holds start now l r = true)
    (frame : ∀ x, x ∉ written → read (if right then r else l) x = read start x)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i)) (hk : ∀ c, Puts vs (k c) (now c))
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
The rows of a side hold its registers, if the statement holds with the numbers of `Now` in the rows of `k`. On the
right, `left` has to hold the registers of the left side.
-/
theorem Paths.side_holds {course : Course} {st : Statement} {right : Bool} {base : Rows} {k : Count → Nat}
    {left : Nat → Nat} {s s' : Paths} {vs : List Word} {zs : List Nat} {start l r : Regs} {now : Now}
    (facts : ∀ f ∈ st.facts, f.Holds start now l r = true)
    (frame : ∀ x, x ∉ (if right then st.rightWritten else st.leftWritten) →
      read (if right then r else l) x = read start x)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i)) (hk : ∀ c, Puts vs (k c) (now c))
    (hleft : right = true → ∀ i : Reg, Puts vs (left i.toNat) (read l i))
    (sound : s.Sound vs course) (h : s.side st right base k left = some (zs, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      ∀ i : Reg, Puts vs' ((Rows.of zs) i.toNat) (read (if right then r else l) i) := by
  obtain ⟨vs', le, sound', places, length, rows⟩ := Paths.rowsBy_holds
    (val := fun i => read (if right then r else l) (.ofNat 5 i)) (first := vs) (places := List.range 32)
    (fun s s' vs1 i z hi le1 sound1 h =>
      Paths.sideRow_holds (List.mem_range.1 hi) facts frame (fun i => (regs i).mono le1)
        (fun c => (hk c).mono le1) (fun hr i => (hleft hr i).mono le1) sound1 h)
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

/-! ## Loads from memory that the round does not write -/

/--
A load whose number gets a row of its own: the row of the address, the row of the number, and how many bytes it
has. Both sides read the same memory, so two loads of the same size from the same address get the same number.
-/
structure Read where
  address : Nat
  number : Nat
  size : Nat
  deriving Repr

/-- The number is what memory `m` holds at the address. -/
def Read.Holds (vs : List Word) (m : Mem) (x : Read) : Prop :=
  ∃ a, Puts vs x.address a ∧ Puts vs x.number (readMem m a x.size)

theorem Read.Holds.mono {vs vs' : List Word} {m : Mem} {x : Read} (h : x.Holds vs m) (le : vs <+: vs') :
    x.Holds vs' m :=
  have ⟨a, ha, hx⟩ := h
  ⟨a, ha.mono le, hx.mono le⟩

/-- A literal that is never true, with `x0` in row `row 0`. -/
def never (row : Rows) : Lit := ⟨row 0, 0, true⟩

/-- The row of the address `rs1 + offset`. -/
def Paths.addressRow (s : Paths) (row : Rows) (rs1 : Reg) (offset : Word) : Option (Nat × Paths) :=
  (Sat.step (s.state row) (.imm .add 3#5 rs1 offset)).map fun t => (t.row 3, s.having t)

/-- A literal that is true only if the `n` bytes at `rs1 + offset` are in part `q`. -/
def Paths.inPart (s : Paths) (row : Rows) (rs1 : Reg) (offset : Word) (n : Nat) (q : Part) : Option (Lit × Paths) :=
  bif Nat.ble n q.size && Nat.blt (q.size + 1 - n) (2 ^ 32) then
    (s.distance row ⟨0, q.reg, q.offset, 0⟩ rs1 offset (q.size + 1 - n)).map fun (_, less, s) => (⟨less, 0, true⟩, s)
  else some (never row, s)

/-- A literal that is true only if the `n` bytes at `rs1 + offset` are in one of the parts. -/
def Paths.inParts (s : Paths) (row : Rows) (rs1 : Reg) (offset : Word) (n : Nat) : List Part → Option (Lit × Paths)
  | [] => some (never row, s)
  | q :: qs =>
    (s.inPart row rs1 offset n q).bind fun (l, s) =>
    (s.inParts row rs1 offset n qs).map fun (m, s) =>
      let (b, s) := s.both l.flip m.flip
      (b.flip, s)

/-- If the addresses of the two loads are the same, so are their numbers. `base` has rows for the registers. -/
def Paths.sameRead (s : Paths) (base : Rows) (x y : Read) : Option Paths :=
  (s.numberRow base 1#32).bind fun (one, s) =>
  (s.calc base .sub x.address y.address).bind fun (da, s) =>
  (s.calc base .sltu da one).bind fun (ea, s) =>
  (s.calc base .sub x.number y.number).bind fun (dw, s) =>
  (s.calc base .sltu dw one).bind fun (ew, s) =>
  (s.calc base .sltu ew ea).map fun (z, s) => s.knowing z 0#32

/-- The same for `x` and each of the loads before of the same size. -/
def Paths.sameReads (s : Paths) (base : Rows) (x : Read) : List Read → Option Paths
  | [] => some s
  | y :: ys =>
    (bif x.size.beq y.size then s.sameRead base x y else some s).bind fun s => s.sameReads base x ys

/--
A load of `op` from `rs1 + offset` into `rd`, with the registers in the rows `row`: a literal that is true only if
the claim allows it, the rows after it, and the new load. Its number is a new row.
-/
def Paths.reading (s : Paths) (memory : List Part) (row : Rows) (op : Load) (rd rs1 : Reg) (offset : Word)
    (reads : List Read) : Option (Lit × Rows × Read × Paths) :=
  (s.addressRow row rs1 offset).bind fun (a, s) =>
  (s.inParts row rs1 offset op.size memory).bind fun (inside, s) =>
    let (hit, s) := s.zeros a inside op.size.log2
    let (w, s) := s.fresh
    let x : Read := ⟨a, w, op.size⟩
    (s.sameReads row x reads).bind fun s =>
    (s.loaded row op rd w).map fun (row, s) => (hit, row, x, s)

section Reads

variable {s s' : Paths} {vs : List Word} {course : Course} {row : Rows} {r : Regs} {start : RV32.State}

theorem never_holds (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) : Settles vs (never row) false :=
  ⟨Nat.zero_lt_succ _, fun rows hr => by
    have z : rows (row 0) = 0#32 := by simpa [read_zero] using regs 0#5 rows hr
    simp [never, Lit.eval, z]⟩

theorem Paths.addressRow_holds {rs1 : Reg} {offset : Word} {a : Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) (h : s.addressRow row rs1 offset = some (a, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' a (read r rs1 + offset) := by
  unfold Paths.addressRow at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have ⟨sound', fits⟩ := Paths.having_holds sound regs ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write, Op.eval] using this

theorem Paths.inPart_holds {rs1 : Reg} {offset : Word} {n : Nat} {q : Part} {l : Lit} (sound : s.Sound vs course)
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (h : s.inPart row rs1 offset n q = some (l, s')) :
    ∃ vs' v, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Settles vs' l v ∧
      (v = true → (q.region start.regs).Has (read r rs1 + offset) n) := by
  unfold Paths.inPart at h
  cases hc : (Nat.ble n q.size && Nat.blt (q.size + 1 - n) (2 ^ 32)) with
  | false =>
    rw [hc, Bool.cond_false] at h
    cases h
    exact ⟨vs, false, List.prefix_rfl, sound, rfl, never_holds regs, fun h => nomatch h⟩
  | true =>
    rw [hc, Bool.cond_true] at h
    obtain ⟨⟨d, less, s1⟩, hd, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨vs1, le1, sound1, same1, -, hless⟩ := Paths.distance_holds sound regs (began q.reg) hd
    refine ⟨vs1, _, le1, sound1, same1, hless, fun hu => ?_⟩
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.2] at hu
    unfold Region.Has Part.region
    simp only
    omega

theorem Paths.inParts_holds {rs1 : Reg} {offset : Word} {n : Nat} :
    ∀ {qs : List Part} {s s' : Paths} {vs : List Word} {l : Lit}, s.Sound vs course →
      (∀ i : Reg, Puts vs i.toNat (read start.regs i)) → (∀ i : Reg, Puts vs (row i.toNat) (read r i)) →
      s.inParts row rs1 offset n qs = some (l, s') →
      ∃ vs' v, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Settles vs' l v ∧
        (v = true → ∃ q ∈ qs, (q.region start.regs).Has (read r rs1 + offset) n) := by
  intro qs
  induction qs with
  | nil =>
    intro s s' vs l sound _ regs h
    cases h
    exact ⟨vs, false, List.prefix_rfl, sound, rfl, never_holds regs, fun h => nomatch h⟩
  | cons q qs ih =>
    intro s s' vs l sound began regs h
    simp only [Paths.inParts] at h
    obtain ⟨⟨l1, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨l2, s2⟩, h2, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    obtain ⟨vs1, v1, le1, sound1, same1, hl1, in1⟩ := Paths.inPart_holds sound began regs h1
    obtain ⟨vs2, v2, le2, sound2, same2, hl2, in2⟩ :=
      ih sound1 (fun i => (began i).mono le1) (fun i => (regs i).mono le1) h2
    obtain ⟨vs3, le3, sound3, same3, hb⟩ := Paths.both_holds sound2 (hl1.mono le2).flip hl2.flip
    refine ⟨vs3, _, le1.trans (le2.trans le3), sound3, same3.trans (same2.trans same1), hb.flip, fun hv => ?_⟩
    cases v1 with
    | true => exact ⟨q, .head _, in1 rfl⟩
    | false =>
      cases v2 with
      | true =>
        obtain ⟨g, hg, has⟩ := in2 rfl
        exact ⟨g, .tail _ hg, has⟩
      | false => cases hv

theorem ult_one (x : Word) : x.ult 1#32 = decide (x = 0#32) := by
  by_cases h : x = 0#32
  · subst h
    rfl
  · have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    simp only [BitVec.ult, BitVec.toNat_ofNat, h, decide_false]
    simp only [Nat.reducePow, Nat.reduceMod, decide_eq_false_iff_not]
    omega

theorem same_zero (a b u v : Word) (h : a = b → u = v) :
    Op.eval .sltu (Op.eval .sltu (Op.eval .sub u v) 1#32) (Op.eval .sltu (Op.eval .sub a b) 1#32) = 0#32 := by
  by_cases e : a = b
  · rw [h e, e]
    simp [Op.eval, ult_one]
  · have : a - b ≠ 0#32 := fun z => e (by simpa using BitVec.sub_eq_iff_eq_add.1 z)
    simp only [Op.eval, ult_one, this, decide_false, Bool.false_eq_true, ↓reduceIte]
    split <;> decide

theorem Paths.sameRead_holds {m : Mem} {x y : Read} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) (hx : x.Holds vs m) (hy : y.Holds vs m)
    (size : x.size = y.size) (h : s.sameRead row x y = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places := by
  obtain ⟨a, ha, hxn⟩ := hx
  obtain ⟨b, hb, hyn⟩ := hy
  simp only [Paths.sameRead] at h
  obtain ⟨⟨one, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨da, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ea, s3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨dw, s4⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ew, s5⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨z, s6⟩, h6, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  obtain ⟨vs1, le1, sound1, same1, hone⟩ := Paths.numberRow_holds sound regs h1
  have regs1 (i : Reg) := (regs i).mono le1
  obtain ⟨vs2, le2, sound2, same2, hda⟩ := Paths.calc_holds sound1 regs1 (ha.mono le1) (hb.mono le1) h2
  have regs2 (i : Reg) := (regs1 i).mono le2
  obtain ⟨vs3, le3, sound3, same3, hea⟩ := Paths.calc_holds sound2 regs2 hda (hone.mono le2) h3
  have regs3 (i : Reg) := (regs2 i).mono le3
  have le13 := le1.trans (le2.trans le3)
  obtain ⟨vs4, le4, sound4, same4, hdw⟩ := Paths.calc_holds sound3 regs3 (hxn.mono le13) (hyn.mono le13) h4
  have regs4 (i : Reg) := (regs3 i).mono le4
  obtain ⟨vs5, le5, sound5, same5, hew⟩ :=
    Paths.calc_holds sound4 regs4 hdw (hone.mono (le2.trans (le3.trans le4))) h5
  have regs5 (i : Reg) := (regs4 i).mono le5
  obtain ⟨vs6, le6, sound6, same6, hz⟩ := Paths.calc_holds sound5 regs5 (hew) (hea.mono (le4.trans le5)) h6
  have zero := same_zero a b (readMem m a x.size) (readMem m b y.size) fun e => by rw [e, size]
  rw [zero] at hz
  exact ⟨vs6, le1.trans (le2.trans (le3.trans (le4.trans (le5.trans le6)))), Paths.knowing_holds sound6 hz,
    same6.trans (same5.trans (same4.trans (same3.trans (same2.trans same1))))⟩

theorem Paths.sameReads_holds {m : Mem} {x : Read} :
    ∀ {ys : List Read} {s s' : Paths} {vs : List Word}, s.Sound vs course →
      (∀ i : Reg, Puts vs (row i.toNat) (read r i)) → x.Holds vs m → (∀ y ∈ ys, y.Holds vs m) →
      s.sameReads row x ys = some s' → ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places := by
  intro ys
  induction ys with
  | nil =>
    intro s s' vs sound _ _ _ h
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl⟩
  | cons y ys ih =>
    intro s s' vs sound regs hxv hys h
    simp only [Paths.sameReads] at h
    obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    have first : ∃ vs1, vs <+: vs1 ∧ s1.Sound vs1 course ∧ s1.places = s.places := by
      cases hs : x.size.beq y.size with
      | true =>
        rw [hs, Bool.cond_true] at h1
        exact Paths.sameRead_holds sound regs hxv (hys y (.head _)) (Nat.eq_of_beq_eq_true hs) h1
      | false =>
        rw [hs, Bool.cond_false] at h1
        cases h1
        exact ⟨vs, List.prefix_rfl, sound, rfl⟩
    obtain ⟨vs1, le1, sound1, same1⟩ := first
    obtain ⟨vs2, le2, sound2, same2⟩ := ih sound1 (fun i => (regs i).mono le1) (hxv.mono le1)
      (fun y hy => (hys y (.tail _ hy)).mono le1) h
    exact ⟨vs2, le1.trans le2, sound2, same2.trans same1⟩

theorem Load.size_pow (op : Load) : 2 ^ op.size.log2 = op.size := by
  cases op <;> rfl

theorem Paths.reading_holds {memory : List Part} {row' : Rows} {op : Load} {rd rs1 : Reg} {offset : Word}
    {reads : List Read} {hit : Lit} {x : Read} {m : Mem} (sound : s.Sound vs course)
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (earlier : ∀ y ∈ reads, y.Holds vs m) (h : s.reading memory row op rd rs1 offset reads = some (hit, row', x, s')) :
    ∃ vs' value, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Settles vs' hit value ∧
      (∀ i : Reg, Puts vs' (row' i.toNat)
        (read (write r rd (op.extend (readMem m (read r rs1 + offset) op.size))) i)) ∧
      (∀ k, 32 ≤ k → row' k = row k) ∧
      (value = true → allowed (memory.map (·.region start.regs)) (read r rs1 + offset) op.size false = true) ∧
      ∀ y ∈ x :: reads, y.Holds vs' m := by
  simp only [Paths.reading] at h
  obtain ⟨⟨a, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨inside, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s4, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨row5, s5⟩, h5, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  obtain ⟨vs1, le1, sound1, same1, ha⟩ := Paths.addressRow_holds sound regs h1
  obtain ⟨vs2, v2, le2, sound2, same2, hin, inside2⟩ := Paths.inParts_holds (start := start) sound1 (fun i => (began i).mono le1)
    (fun i => (regs i).mono le1) h2
  have le12 := le1.trans le2
  obtain ⟨vs3, le3, sound3, same3, hzero⟩ := Paths.zeros_holds sound2 hin (ha.mono le2)
    (show op.size.log2 ≤ 32 by cases op <;> decide)
  have le13 := le12.trans le3
  let v := readMem m (read r rs1 + offset) op.size
  obtain ⟨sound4, same4, hw⟩ := Paths.fresh_holds sound3 v
  have le4 : vs3 <+: vs3 ++ [v] := List.prefix_append ..
  have le14 := le13.trans le4
  have hx : Read.Holds (vs3 ++ [v]) m ⟨a, (s2.zeros a inside op.size.log2).2.fresh.1, op.size⟩ :=
    ⟨_, (ha.mono (le2.trans (le3.trans le4))), hw⟩
  obtain ⟨vs5, le5, sound5, same5⟩ := Paths.sameReads_holds (row := row) (r := r) sound4
    (fun i => (regs i).mono le14) hx (fun y hy => (earlier y hy).mono le14) h4
  obtain ⟨vs6, le6, sound6, same6, rows6, behind⟩ := Paths.loaded_holds sound5
    (fun i => (regs i).mono (le14.trans le5)) (hw.mono le5) h5
  refine ⟨vs6, _, le14.trans (le5.trans le6), sound6,
    same6.trans (same5.trans (same4.trans (same3.trans (same2.trans same1)))), hzero.mono (le4.trans (le5.trans le6)),
    rows6, behind, fun hv => ?_, fun y hy => ?_⟩
  · obtain ⟨on, al⟩ := Bool.and_eq_true_iff.1 hv
    obtain ⟨q, hq, has⟩ := inside2 on
    rw [Load.size_pow] at al
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map]
    refine ⟨of_decide_eq_true al, _, ⟨q, hq, rfl⟩, by simpa using has⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact hx.mono (le5.trans le6)
    · exact (earlier y hy).mono (le14.trans (le5.trans le6))

end Reads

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

/--
One step at the first of the open places. A load gets a row of its own for its number, and a literal that is true
only if the claim allows it; if that is false, the place goes to `nowhere`. Other instructions are done by
`Paths.step`, without cells of memory. `reads` are the loads before.
-/
def Paths.legStep (code : List Encoded) (at' : Index (Encoded × Nat)) (memory : List Part) (order : Option Order)
    (reads : List Read) (s : Paths) : Option (Paths × List Read) :=
  match s.places with
  | [] => none
  | p :: rest =>
    match (at'.find p.index).bind Encoded.decode with
    | some (.load op rd rs1 offset) =>
      bif Nat.blt (p.index + 1) code.length then
        match ({ s with places := rest } : Paths).reading memory p.row op rd rs1 offset reads with
        | none => none
        | some (hit, row, x, s) =>
          let (there, s) := s.both p.guard hit
          let (miss, s) := s.both p.guard hit.flip
          some ((s.leave code order { p with guard := miss }).arrive order emptyLayout.width
            { p with index := p.index + 1, guard := there, row }, x :: reads)
      else none
    | _ => (s.step code at' emptyLayout order).map (·, reads)

/-- Goes on until the first open place has its turn behind the last instruction, for at most `limit` steps. -/
def Paths.legFollow (code : List Encoded) (at' : Index (Encoded × Nat)) (memory : List Part) (order : Option Order) :
    Nat → List Read → Paths → Option (Paths × List Read)
  | 0, reads, s => some (s, reads)
  | limit + 1, reads, s =>
    match s.places with
    | [] => none
    | p :: _ =>
      if code.length ≤ p.turn then some (s, reads)
      else
        match s.legStep code at' memory order reads with
        | none => none
        | some (s, reads) => s.ready (legFollow code at' memory order limit reads)

section Legs

variable {code : List Encoded} {memory : List Part} {start l : RV32.State} {from' : Nat} {s s' : Paths}
  {vs : List Word} {reads reads' : List Read} {course : Course}

theorem Paths.legStep_holds {order : Option Order}
    (sound : s.Sound vs (Course.leg code (memory.map (·.region start.regs)) from' l))
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (earlier : ∀ y ∈ reads, y.Holds vs l.mem)
    (h : s.legStep code (lines code) memory order reads = some (s', reads')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' (Course.leg code (memory.map (·.region start.regs)) from' l) ∧
      (s.Open vs (Course.leg code (memory.map (·.region start.regs)) from' l) →
        s'.Open vs' (Course.leg code (memory.map (·.region start.regs)) from' l)) ∧
      ∀ y ∈ reads', y.Holds vs' l.mem := by
  have follows := Course.leg_follows code (memory.map (·.region start.regs)) from' l
  have empty : Layout.Holds emptyLayout (memory.map (·.region start.regs)) start.regs [] :=
    ⟨rfl, fun slot hs => absurd hs Index.not_mem_empty⟩
  unfold Paths.legStep at h
  split at h
  · cases h
  · rename_i p rest hs
    split at h
    · rename_i op rd rs1 offset hd
      simp only [lines, Index.find_ofList] at hd
      cases hn : Nat.blt (p.index + 1) code.length with
      | false =>
        rw [hn, Bool.cond_false] at h
        cases h
      | true =>
      rw [hn, Bool.cond_true] at h
      have hnext : p.index + 1 < code.length := by simpa using hn
      split at h
      · cases h
      · rename_i hit row x s1 hq
        cases h
        obtain ⟨here, now, hp⟩ := sound.places p (hs ▸ .head _)
        let s0 : Paths := { s with places := rest }
        have sound0 : s0.Sound vs (Course.leg code (memory.map (·.region start.regs)) from' l) :=
          ⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
            fun q hq => sound.places q (hs ▸ .tail _ hq)⟩
        have others : s.Open vs (Course.leg code (memory.map (·.region start.regs)) from' l) →
            here = true ∨ s0.Open vs (Course.leg code (memory.map (·.region start.regs)) from' l) := by
          rintro ⟨q, hq, _, there⟩
          rw [hs] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact .inl (hp.guard.unique there.guard)
          · exact .inr ⟨q, hq, _, there⟩
        have regs (i : Reg) : Puts vs (p.row i.toNat) (read now.regs i) :=
          held_reg [] now i ▸ hp.row i.toNat (by simp [Course.leg, i.isLt])
        obtain ⟨vs1, value, le1, sound1, same1, hhit, rows, -, ok, reads1⟩ :=
          Paths.reading_holds (m := l.mem) sound0 began regs earlier hq
        obtain ⟨vs2, le2, sound2, same2, hthere⟩ := both_holds sound1 (hp.guard.mono le1) hhit
        have le := le1.trans le2
        obtain ⟨vs3, le3, sound3, same3, hmiss⟩ := both_holds sound2 (hp.guard.mono le) (hhit.mono le2).flip
        have le := le.trans le3
        have missed : Place.Holds { p with guard := ((s1.both p.guard hit).2.both p.guard hit.flip).1 } vs3
            (Course.leg code (memory.map (·.region start.regs)) from' l) (here && !value) now :=
          ⟨fun h => hp.run (Bool.and_eq_true_iff.1 h).1, hmiss, (hp.mono le).row⟩
        have ⟨sound4, open4⟩ := leave_holds (order := order) follows sound3 missed
        let now' : RV32.State :=
          ⟨write now.regs rd (op.extend (readMem l.mem (read now.regs rs1 + offset) op.size)), l.mem⟩
        have there : Place.Holds { p with index := p.index + 1, guard := (s1.both p.guard hit).1, row } vs3
            (Course.leg code (memory.map (·.region start.regs)) from' l) (here && value) now' := by
          refine ⟨fun h => ?_, hthere.mono le3,
            holds_rows (fun i => (rows i).mono (le2.trans le3)) (fun _ _ _ h => by simp [Course.leg] at h)⟩
          have ⟨h, on⟩ := Bool.and_eq_true_iff.1 h
          have at' := hp.run h
          have step : RV32.step code (memory.map (·.region start.regs)) p.index now =
              some (.at (p.index + 1) now') := by
            simp only [RV32.step, hd]
            rw [ite_eq_left_of_eq_true _ _ (eq_true (ok on)), at'.1]
          exact follows.step at' (by omega) hnext step fun _ _ => (congrFun at'.1 _).symm
        obtain ⟨vs4, le4, sound5, open5⟩ := arrive_holds (order := order) sound4 rfl there
        refine ⟨vs4, le.trans le4, sound5, fun h => open5 ?_,
          fun y hy => ?_⟩
        · rcases others h with rfl | h
          · cases value with
            | true => exact .inl rfl
            | false => exact .inr (open4 (.inl rfl))
          · exact .inr (open4 (.inr (h.mono le (same3.trans (same2.trans same1)))))
        · exact (reads1 y hy).mono (le2.trans (le3.trans le4))
    · obtain ⟨s1, hs1, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      obtain ⟨vs1, le1, sound1, open1⟩ := Paths.step_holds follows sound ⟨began, empty⟩ hs1
      exact ⟨vs1, le1, sound1, open1, fun y hy => (earlier y hy).mono le1⟩

theorem Paths.legFollow_fits {order : Option Order} {limit : Nat}
    (fits : s.Fits vs (Course.leg code (memory.map (·.region start.regs)) from' l))
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (earlier : ∀ y ∈ reads, y.Holds vs l.mem)
    (h : Paths.legFollow code (lines code) memory order limit reads s = some (s', reads')) :
    ∃ vs', vs <+: vs' ∧ s'.Fits vs' (Course.leg code (memory.map (·.region start.regs)) from' l) ∧
      ∀ y ∈ reads', y.Holds vs' l.mem := by
  induction limit generalizing s vs reads with
  | zero =>
    cases h
    exact ⟨vs, List.prefix_rfl, fits, earlier⟩
  | succ limit ih =>
    unfold Paths.legFollow at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨vs, List.prefix_rfl, fits, earlier⟩
      · split at h
        · cases h
        · rename_i s1 reads1 hs
          rw [Paths.ready_eq] at h
          obtain ⟨vs1, le1, sound, one, earlier1⟩ := Paths.legStep_holds fits.sound began earlier hs
          obtain ⟨vs2, le2, fits', earlier2⟩ :=
            ih ⟨sound, one fits.one⟩ (fun i => (began i).mono le1) earlier1 h
          exact ⟨vs2, le1.trans le2, fits', earlier2⟩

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
turns behind the last instruction. The first place goes on at `turn`. The result is the place at `stop`, the
others, and the loads so far.
-/
def Paths.leg (code : List Encoded) (memory : List Part) (head from' stop turn limit : Nat) (row : Rows)
    (reads : List Read) (s : Paths) : Option (Place × List Place × List Read × Paths) :=
  if from' < code.length then
    match ({ s with places := [{ index := from', turn, guard := ⟨row 0, 0, false⟩, row }] } : Paths).legFollow code
        (lines code) memory (some (legOrder code head)) limit reads with
    | none => none
    | some (s, reads) => (s.landed stop).map fun (p, others) => (p, others, reads, s)
  else none

theorem Paths.leg_holds {code : List Encoded} {memory : List Part} {head from' stop turn limit : Nat} {row : Rows}
    {s s' : Paths} {vs : List Word} {course' : Course} {start l : RV32.State} {p : Place} {others : List Place}
    {reads reads' : List Read}
    (sound : s.Sound vs course') (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i))
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read l.regs i)) (earlier : ∀ y ∈ reads, y.Holds vs l.mem)
    (h : s.leg code memory head from' stop turn limit row reads = some (p, others, reads', s')) :
    ∃ vs' now, from' < code.length ∧ vs <+: vs' ∧
      s'.Sound vs' (Course.leg code (memory.map (·.region start.regs)) from' l) ∧
      (∀ i : Reg, Puts vs' (p.row i.toNat) (read now.regs i)) ∧
      ((Course.leg code (memory.map (·.region start.regs)) from' l).Here stop now ∨
        ∃ q ∈ others, Settles vs' q.guard true) ∧
      ∀ y ∈ reads', y.Holds vs' l.mem := by
  unfold Paths.leg at h
  split at h
  · rename_i inside
    split at h
    · cases h
    · rename_i s1 reads1 hs
      obtain ⟨⟨p', others'⟩, hl, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      have here : Place.Holds { index := from', turn, guard := ⟨row 0, 0, false⟩, row } vs
          (Course.leg code (memory.map (·.region start.regs)) from' l) true l := by
        refine ⟨fun _ => ⟨rfl, fun h => absurd inside (by simp only at h; omega), fun _ => .refl⟩,
          ⟨Nat.zero_lt_succ _, fun rows hr => ?_⟩, holds_rows regs (fun _ _ _ h => by simp [Course.leg] at h)⟩
        have z : rows (row 0) = 0#32 := by simpa [read_zero] using regs 0#5 rows hr
        simp [Lit.eval, z]
      have fits : Paths.Fits { s with places := [{ index := from', turn, guard := ⟨row 0, 0, false⟩, row }] } vs
          (Course.leg code (memory.map (·.region start.regs)) from' l) :=
        ⟨⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
          fun q hq => by cases List.mem_singleton.1 hq; exact ⟨true, l, here⟩⟩, ⟨_, .head _, l, here⟩⟩
      obtain ⟨vs1, le1, fits1, earlier1⟩ := Paths.legFollow_fits fits began earlier hs
      obtain ⟨now, prow, there⟩ := Paths.landed_fits hl fits1
      refine ⟨vs1, now, inside, le1, fits1.sound, fun i => ?_, there, earlier1⟩
      exact held_reg [] now i ▸ prow i.toNat (by simp [Course.leg, i.isLt])
  · cases h

/--
Goes `rounds` times round the loop from its start, with the registers in the rows `row`. The result is the rows at
the start of the loop after that, the places where a run would be that did not come back each time, and the loads.
-/
def Paths.legs (code : List Encoded) (memory : List Part) (head limit : Nat) :
    Nat → Rows → List Read → Paths → Option (Rows × List Place × List Read × Paths)
  | 0, row, reads, s => some (row, [], reads, s)
  | rounds + 1, row, reads, s =>
    match s.leg code memory head head head 0 limit row reads with
    | none => none
    | some (p, others, reads, s) =>
      match Paths.legs code memory head limit rounds p.row reads s with
      | none => none
      | some (row, more, reads, s) => some (row, others ++ more, reads, s)

theorem Paths.legs_holds {code : List Encoded} {memory : List Part} {head limit rounds : Nat} {start : RV32.State}
    {m : Mem} :
    ∀ {row row' : Rows} {s s' : Paths} {vs : List Word} {course : Course} {l : RV32.State} {others : List Place}
      {reads reads' : List Read}, s.Sound vs course → (∀ i : Reg, Puts vs i.toNat (read start.regs i)) →
      (∀ i : Reg, Puts vs (row i.toNat) (read l.regs i)) → l.mem = m → (∀ y ∈ reads, y.Holds vs m) →
      Paths.legs code memory head limit rounds row reads s = some (row', others, reads', s') →
      ∃ vs' now course', vs <+: vs' ∧ s'.Sound vs' course' ∧ (∀ i : Reg, Puts vs' (row' i.toNat) (read now.regs i)) ∧
        ((now.mem = m ∧ Reaches code (memory.map (·.region start.regs)) head l head now) ∨
          ∃ q ∈ others, Settles vs' q.guard true) ∧
        ∀ y ∈ reads', y.Holds vs' m := by
  induction rounds with
  | zero =>
    intro row row' s s' vs course l others reads reads' sound _ regs mem earlier h
    cases h
    exact ⟨vs, l, course, List.prefix_rfl, sound, regs, .inl ⟨mem, .refl⟩, earlier⟩
  | succ rounds ih =>
    intro row row' s s' vs course l others reads reads' sound began regs mem earlier h
    subst mem
    simp only [Paths.legs] at h
    split at h
    · cases h
    rename_i p first reads1 s1 hleg
    split at h
    · cases h
    rename_i more _ _ hlegs
    cases h
    obtain ⟨vs1, now1, inside, le1, sound1, prow, there1, earlier1⟩ :=
      Paths.leg_holds sound began regs earlier hleg
    -- a run that did not come back goes on from the same registers here, with the memory of the start
    obtain ⟨vs2, now2, course2, le2, sound2, rows, there2, earlier2⟩ := ih (l := ⟨now1.regs, l.mem⟩) sound1
      (fun i => (began i).mono le1) prow rfl earlier1 hlegs
    refine ⟨vs2, now2, course2, le1.trans le2, sound2, rows, ?_, earlier2⟩
    rcases there1 with here | ⟨q, hq, settles⟩
    · rcases there2 with ⟨mem, reaches⟩ | ⟨q, hq, settles⟩
      · have same : (⟨now1.regs, l.mem⟩ : RV32.State) = now1 := by rw [← here.1]
        rw [same] at reaches
        exact .inl ⟨mem, (here.2.2 inside).trans reaches⟩
      · exact .inr ⟨q, List.mem_append_right _ hq, settles⟩
    · exact .inr ⟨q, List.mem_append_left _ hq, settles.mono le2⟩

/-! ## The numbers that change from step to step -/

/-- A row for each number of `Now`. -/
def countRows (k forward backward : Nat) : Count → Nat
  | .done => k
  | .forward => forward
  | .backward => backward

/-- The rows of the numbers of `Now` at the start and at the end of a step, and the words that the sums get by it. -/
structure Counts where
  now : Count → Nat
  after : Count → Nat
  reads : List Read

/--
The rows of `k` and the sums for a step from `k`, with `k` in row `k`. The sums before the step are new rows, about
which there are no clauses. So are the two words that the step adds to them, the one at place `k` from the first and
the one at place `k` from the last. Those are loads like the ones of the code, so a load of the code from the same
address gets the same number.
-/
def Paths.counts (st : Statement) (base : Rows) (k : Nat) (s : Paths) : Option (Counts × Paths) :=
  let x0 := base 0
  let next : Expr := .op .add (.count .done) (.const 1#32)
  match s.expr base (countRows k x0 x0) next with
  | none => none
  | some (k1, s) =>
    match st.words with
    | none => some (⟨countRows k x0 x0, countRows k1 x0 x0, []⟩, s)
    | some first =>
      match ofLinear first with
      | none => none
      | some first =>
        match s.expr base (fun _ => x0) first with
        | none => none
        | some (first, s) =>
          -- the row of the first address goes in the place of a sum
          let place (i : Expr) : Expr := .op .add (.count .forward) (.imm .sll i 2#32)
          match s.expr base (countRows k first x0) (place (.count .done)) with
          | none => none
          | some (a, s) =>
            match s.expr base (countRows k first x0)
                (place (.op .sub (.imm .srl (.reg st.rounds) (.ofNat 32 st.shift)) next)) with
            | none => none
            | some (b, s) =>
              let (forward, s) := s.fresh
              let (backward, s) := s.fresh
              let (x, s) := s.fresh
              let (y, s) := s.fresh
              match s.calc base .add forward x with
              | none => none
              | some (forward1, s) =>
                match s.calc base .add backward y with
                | none => none
                | some (backward1, s) =>
                  some (⟨countRows k forward backward, countRows k1 forward1 backward1, [⟨a, x, 4⟩, ⟨b, y, 4⟩]⟩, s)

/-- The rows of `k` and the sums when all steps are done, with `k` in row `k`: both sums are that of all words. -/
def Paths.countsAtEnd (st : Statement) (base : Rows) (k : Nat) (s : Paths) : (Count → Nat) × Paths :=
  match st.words with
  | none => (countRows k (base 0) (base 0), s)
  | some _ => (countRows k s.fresh.1 s.fresh.1, s.fresh.2)

theorem Paths.countsAtEnd_holds {st : Statement} {base : Rows} {k : Nat} {s : Paths} {vs : List Word} {course : Course}
    {start : RV32.State} {kv : Word} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start.regs i)) (hk : Puts vs k kv) :
    ∃ vs', vs <+: vs' ∧ (s.countsAtEnd st base k).2.Sound vs' course ∧
      ∀ c, Puts vs' ((s.countsAtEnd st base k).1 c) (st.now start kv 0 c) := by
  have x0 : Puts vs (base 0) 0#32 := by simpa [read_zero] using regs 0#5
  unfold Paths.countsAtEnd
  split
  · rename_i none
    refine ⟨vs, List.prefix_rfl, sound, fun c => ?_⟩
    cases c <;> simpa [countRows, Statement.now, Statement.sum, none]
  · obtain ⟨sound', -, h⟩ := Paths.fresh_holds sound (st.sum start kv.toNat)
    refine ⟨_, List.prefix_append .., sound', fun c => ?_⟩
    cases c
    · exact hk.mono (List.prefix_append ..)
    · exact h
    · simpa [countRows, Statement.now, Statement.sum_zero] using h

theorem Paths.counts_holds {st : Statement} {base : Rows} {k : Nat} {s s' : Paths} {counts : Counts} {vs : List Word}
    {course : Course} {start : RV32.State} {kv : Word} {n : Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start.regs i)) (hk : Puts vs k kv) (small : st.shift < 32)
    (total : 2 ^ st.shift * (kv.toNat + (n + 1)) = (read start.regs st.rounds).toNat)
    (h : s.counts st base k = some (counts, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      (∀ c, Puts vs' (counts.now c) (st.now start kv (n + 1) c)) ∧
      (∀ c, Puts vs' (counts.after c) (st.now start (kv + 1#32) n c)) ∧ ∀ x ∈ counts.reads, x.Holds vs' start.mem := by
  have x0 : Puts vs (base 0) 0#32 := by simpa [read_zero] using regs 0#5
  have most := (read start.regs st.rounds).isLt
  have fewer : kv.toNat + (n + 1) ≤ 2 ^ st.shift * (kv.toNat + (n + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have next : (kv + 1#32).toNat = kv.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Paths.counts at h
  simp only at h
  split at h
  · cases h
  rename_i k1 s1 h1
  obtain ⟨vs1, le1, sound1, places1, hk1⟩ := Paths.expr_holds (now := fun c => if c = .done then kv else 0#32) _ sound
    regs (fun c => by cases c <;> simpa [countRows]) h1
  simp only [Expr.eval, Op.eval, ite_true] at hk1
  split at h
  · rename_i none
    cases h
    refine ⟨vs1, le1, sound1, places1, fun c => ?_, fun c => ?_, fun _ h => absurd h List.not_mem_nil⟩
    · cases c <;> simp only [countRows, Statement.now, Statement.sum, none, BitVec.sub_zero]
      · exact hk.mono le1
      · exact x0.mono le1
      · exact x0.mono le1
    · cases c <;> simp only [countRows, Statement.now, Statement.sum, none, BitVec.sub_zero]
      · exact hk1
      · exact x0.mono le1
      · exact x0.mono le1
  rename_i first words
  split at h
  · cases h
  rename_i e he
  split at h
  · cases h
  rename_i firstRow s2 h2
  obtain ⟨vs2, le2, sound2, places2, hfirst⟩ := Paths.expr_holds (now := fun _ => 0#32) _ sound1
    (fun i => (regs i).mono le1) (fun _ => x0.mono le1) h2
  rw [ofLinear_eval he] at hfirst
  have up2 := le1.trans le2
  let now : Now := fun c => match c with
    | .done => kv
    | .forward => first.eval start.regs fun _ => 0#32
    | .backward => 0#32
  have hnow (c : Count) : Puts vs2 (countRows k firstRow (base 0) c) (now c) := by
    cases c
    · exact hk.mono up2
    · exact hfirst
    · exact x0.mono up2
  split at h
  · cases h
  rename_i a s3 h3
  obtain ⟨vs3, le3, sound3, places3, ha⟩ := Paths.expr_holds _ sound2 (fun i => (regs i).mono up2) hnow h3
  split at h
  · cases h
  rename_i b s4 h4
  obtain ⟨vs4, le4, sound4, places4, hb⟩ := Paths.expr_holds _ sound3 (fun i => (regs i).mono (up2.trans le3))
    (fun c => (hnow c).mono le3) h4
  have up4 := up2.trans (le3.trans le4)
  -- the addresses of the two words
  have whole : Op.eval .srl (read start.regs st.rounds) (.ofNat 32 st.shift) = .ofNat 32 (kv.toNat + (n + 1)) :=
    srl_scaled small (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), total])
  have left : BitVec.ofNat 32 (kv.toNat + (n + 1)) - (kv + 1#32) = .ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, next, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have four (x : Word) : Op.eval .sll x 2#32 = 4#32 * x := shift_eval x (j := 2) (by decide)
  simp only [Expr.eval, four, whole] at ha hb
  simp only [Op.eval, now, left] at ha hb
  -- the sums and the words
  let word (i : Nat) := readMem start.mem ((first.eval start.regs fun _ => 0#32) + 4#32 * .ofNat 32 i) 4
  have sum_succ (i : Nat) : st.sum start (i + 1) = st.sum start i + word i := by
    simp only [Statement.sum, words]
    exact wordsSum_succ ..
  obtain ⟨sound5, places5, hf⟩ := Paths.fresh_holds sound4 (st.now start kv (n + 1) .forward)
  have le5 := List.prefix_append vs4 [st.now start kv (n + 1) .forward]
  obtain ⟨sound6, places6, hbw⟩ := Paths.fresh_holds sound5 (st.now start kv (n + 1) .backward)
  have le6 := List.prefix_append (vs4 ++ [st.now start kv (n + 1) .forward]) [st.now start kv (n + 1) .backward]
  obtain ⟨sound7, places7, hx⟩ := Paths.fresh_holds sound6 (word kv.toNat)
  have le7 := List.prefix_append (vs4 ++ [st.now start kv (n + 1) .forward] ++ [st.now start kv (n + 1) .backward])
    [word kv.toNat]
  obtain ⟨sound8, places8, hy⟩ := Paths.fresh_holds sound7 (word n)
  have le8 := List.prefix_append (vs4 ++ [st.now start kv (n + 1) .forward] ++ [st.now start kv (n + 1) .backward] ++
    [word kv.toNat]) [word n]
  have up8 := up4.trans (le5.trans (le6.trans (le7.trans le8)))
  split at h
  · cases h
  rename_i f1 s9 h9
  obtain ⟨vs9, le9, sound9, places9, hf1⟩ := Paths.calc_holds sound8 (fun i => (regs i).mono up8)
    (hf.mono (le6.trans (le7.trans le8))) (hx.mono le8) h9
  split at h
  · cases h
  rename_i b1 s10 h10
  obtain ⟨vs10, le10, sound10, places10, hb1⟩ := Paths.calc_holds sound9 (fun i => (regs i).mono (up8.trans le9))
    (hbw.mono (le7.trans (le8.trans le9))) (hy.mono le9) h10
  cases h
  have rest := le9.trans le10
  refine ⟨vs10, up8.trans rest, sound10, ?_, fun c => ?_, fun c => ?_, fun x hx' => ?_⟩
  · rw [places10, places9, places8, places7, places6, places5, places4, places3, places2, places1]
  · cases c
    · exact hk.mono (up8.trans rest)
    · exact hf.mono (le6.trans (le7.trans (le8.trans rest)))
    · exact hbw.mono (le7.trans (le8.trans rest))
  · cases c
    · exact hk1.mono (le2.trans (le3.trans (le4.trans (le5.trans (le6.trans (le7.trans (le8.trans rest)))))))
    · have := hf1.mono le10
      simp only [Op.eval, Statement.now] at this
      simp only [countRows, Statement.now, next, sum_succ]
      exact this
    · simp only [Op.eval, Statement.now, sum_succ n] at hb1
      simp only [countRows, Statement.now, next, show kv.toNat + 1 + n = kv.toNat + (n + 1) by omega]
      have same (x y z : Word) : x - (y + z) + z = x - y := by bv_omega
      rw [same] at hb1
      exact hb1
  · have to4 := le5.trans (le6.trans (le7.trans (le8.trans rest)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · refine ⟨_, ha.mono (le4.trans to4), ?_⟩
      simpa [word] using hx.mono (le8.trans rest)
    · exact ⟨_, hb.mono to4, hy.mono rest⟩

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
def Paths.factRow (st : Statement) (base : Rows) (k : Count → Nat) (s : Paths) (j : Nat) : Option (Nat × Paths) :=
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
def factValue (st : Statement) (start : Regs) (now : Now) (j : Nat) : Word :=
  match st.facts[j]? with
  | some (.linear _ _ v) => v.eval start now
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

theorem Paths.factRows_holds {st : Statement} {base : Rows} {k : Count → Nat} {s s' : Paths} {vs : List Word}
    {course : Course} {start : Regs} {now : Now} {zs : List Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i)) (hk : ∀ c, Puts vs (k c) (now c))
    (h : s.rowsBy (Paths.factRow st base k) (List.range st.facts.length) = some (zs, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧
      ∀ j < st.facts.length, Puts vs' (zs.getD j 0) (factValue st start now j) := by
  obtain ⟨vs', le, sound', -, -, rows⟩ := Paths.rowsBy_holds (val := factValue st start now) (first := vs)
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
              Paths.expr_holds e sound1 (fun i => (regs i).mono le1) (fun c => (hk c).mono le1) h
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
    {families : List Family} {known : List Known} {vs : List Word} {start l r : Regs} {now : Now}
    (contradiction : ∀ rows,
      (∀ f ∈ (checkProblem st base a b zs others next families known).families, f.Holds rows) →
      (∀ k ∈ (checkProblem st base a b zs others next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (rowA : ∀ i < 32, Puts vs (a i) (read l (.ofNat 5 i))) (rowB : ∀ i < 32, Puts vs (b i) (read r (.ofNat 5 i)))
    (rowBase : ∀ i < 32, Puts vs (base i) (read start (.ofNat 5 i)))
    (rowZ : ∀ j < st.facts.length, Puts vs (zs.getD j 0) (factValue st start now j)) :
    (∀ g ∈ others, ¬ Settles vs g true) ∧ (∀ f ∈ st.facts, f.Holds start now l r = true) ∧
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

/-! ## One step -/

/-- One step of both loops: rows at its start and at its end, the places where a run would be that did not come back,
and the loads. -/
structure Legs where
  /-- the rows of `k` and the sums, at the start and at the end -/
  now : Count → Nat
  after : Count → Nat
  /-- the rows of the registers at the start -/
  left : Rows
  right : Rows
  /-- the same at the end -/
  leftAfter : Rows
  rightAfter : Rows
  others : List Place
  reads : List Read
  s : Paths

/--
Follows both sides for one step from where the statement holds. The rows start with the registers at the start of the
code, and a row for `k * 2 ^ shift`, which is below the number in the register `rounds`, and has zeros below bit
`shift`. The registers of both sides at the start of the step are in rows that the statement gives. Then each side
goes as many rounds as the statement says, each in at most `limit` steps.
-/
def roundLegs (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Legs :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  let scaled := s.fresh.1
  match s.fresh.2.calc base .sltu scaled (base st.rounds.toNat) with
  | none => none
  | some (below, s) =>
    match ((s.knowing below 1#32).multiple scaled (2 ^ st.shift)).calcImm base .srl scaled (.ofNat 32 st.shift) with
    | none => none
    | some (kRow, s) =>
      match s.counts st base kRow with
      | none => none
      | some (counts, s) =>
        match s.side st false base counts.now (fun _ => 0) with
        | none => none
        | some (lzs, s) =>
          match s.side st true base counts.now (Rows.of lzs) with
          | none => none
          | some (rzs, s) =>
            match Paths.legs c.left c.memory leftHead limit st.leftRounds (Rows.of lzs) counts.reads s with
            | none => none
            | some (left, lefts, reads, s) =>
              match Paths.legs c.right c.memory rightHead limit st.rightRounds (Rows.of rzs) reads s with
              | none => none
              | some (right, rights, reads, s) =>
                some ⟨counts.now, counts.after, .of lzs, .of rzs, left, right, lefts ++ rights, reads, s⟩

/-- What contradicts itself if the statement holds again after one step from the start of both loops. -/
def roundProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let base := (start 32 c.assume).row
  match roundLegs c st leftHead rightHead limit with
  | none => none
  | some legs =>
    match legs.s.rowsBy (Paths.factRow st base legs.after) (List.range st.facts.length) with
    | none => none
    | some (zs, s) =>
      some (checkProblem st base legs.leftAfter legs.rightAfter zs (legs.others.map (·.guard)) s.next s.families
        s.known)

/--
If the empty clause follows from the clauses for a step, then the statement comes back after one step of both
loops, for every input that meets the conditions of the claim.
-/
theorem round_of_derived (c : Claim) (st : Statement) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (roundProblem c st leftHead rightHead limit) room)
      (knownFalse (roundProblem c st leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (small : st.shift < 32) (s : RV32.State)
    (hr : ∀ cond ∈ c.assume, cond.Holds s.regs) (n : Nat) (l r : RV32.State) (holds : st.Holds s (n + 1) l r) :
    ∃ l' r', Reaches c.left (c.parts s.regs) leftHead l leftHead l' ∧
      Reaches c.right (c.parts s.regs) rightHead r rightHead r' ∧ st.Holds s n l' r' := by
  obtain ⟨k, hk, lmem, rmem, facts, lframe, rframe⟩ := holds
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  -- the rows at the start: the registers, and what the conditions need
  obtain ⟨first, next, places, began⟩ := start_rows (width := 32) (bytes := []) (given := [])
    (holds := fun i => read s.regs (.ofNat 5 i)) hr (Nat.le_refl _) (fun i => by simp) (by simp) (by simp)
  have regs (i : Reg) : Puts first ((start 32 c.assume).row i.toNat) (read s.regs i) := by
    rw [start_row i.isLt]
    simpa using places i.toNat i.isLt
  have own (i : Reg) : Puts first i.toNat (read s.regs i) := by simpa using places i.toNat i.isLt
  let course : Course := ⟨[], fun _ _ => True⟩
  have sound0 : (Paths.ofState (start 32 c.assume)).Sound first course := Paths.ofState_sound next began
  have pos : 0 < 2 ^ st.shift := Nat.two_pow_pos _
  have most := (read s.regs st.rounds).isLt
  have less : 2 ^ st.shift * k.toNat < (read s.regs st.rounds).toNat := by
    rw [← hk]
    exact Nat.mul_lt_mul_of_pos_left (by omega) pos
  have scaled : (BitVec.ofNat 32 (2 ^ st.shift * k.toNat)).toNat = 2 ^ st.shift * k.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨sound1, -, hscaled⟩ := Paths.fresh_holds sound0 (BitVec.ofNat 32 (2 ^ st.shift * k.toNat))
  have le1 : first <+: first ++ [BitVec.ofNat 32 (2 ^ st.shift * k.toNat)] := List.prefix_append ..
  unfold roundProblem at hp
  simp only at hp
  split at hp
  · cases hp
  rename_i legs hlegs
  unfold roundLegs at hlegs
  simp only at hlegs
  split at hlegs
  · cases hlegs
  rename_i below s2 hcalc
  obtain ⟨vs2, le2, sound2, -, hbelow⟩ := Paths.calc_holds sound1 (fun i => (regs i).mono le1) hscaled
    ((regs st.rounds).mono le1) hcalc
  have lt : (BitVec.ofNat 32 (2 ^ st.shift * k.toNat)).ult (read s.regs st.rounds) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    rwa [scaled]
  have sound3 := Paths.multiple_holds (z := (Paths.ofState (start 32 c.assume)).fresh.1) (n := 2 ^ st.shift)
    (Paths.knowing_holds sound2 (w := 1#32) (by simpa [Op.eval, lt] using hbelow)) (hscaled.mono le2)
    (by rw [scaled]; exact Nat.mul_mod_right ..)
  have up1 := le1.trans le2
  split at hlegs
  · cases hlegs
  rename_i kRow s3 hshift
  obtain ⟨vs3, le3, sound3', -, hkrow⟩ := Paths.calcImm_holds sound3 (fun i => (regs i).mono up1) (hscaled.mono le2)
    hshift
  rw [srl_scaled small scaled.symm] at hkrow
  have up1 := up1.trans le3
  split at hlegs
  · cases hlegs
  rename_i counts sc hcounts
  obtain ⟨vsc, lec, soundc, -, now, after, words⟩ :=
    Paths.counts_holds sound3' (fun i => (regs i).mono up1) hkrow small hk hcounts
  have up1 := up1.trans lec
  split at hlegs
  · cases hlegs
  rename_i lzs s4 hlside
  obtain ⟨vs4, le4, sound4, -, lrows⟩ := Paths.side_holds (right := false) (l := l.regs) (r := r.regs) facts
    (by simpa using lframe) (fun i => (regs i).mono up1) now (fun h => absurd h (by simp)) soundc hlside
  simp only [Bool.false_eq_true, ite_false] at lrows
  have up2 := up1.trans le4
  split at hlegs
  · cases hlegs
  rename_i rzs s5 hrside
  obtain ⟨vs5, le5, sound5, -, rrows⟩ := Paths.side_holds (right := true) (l := l.regs) (r := r.regs) facts
    (by simpa using rframe) (fun i => (regs i).mono up2) (fun c => (now c).mono le4) (fun _ => lrows) sound4
    hrside
  simp only [ite_true] at rrows
  have up3 := up2.trans le5
  split at hlegs
  · cases hlegs
  rename_i leftAfter lefts reads s6 hlleg
  obtain ⟨vs6, nowL, _, le6, sound6, prow, thereL, readsL⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    sound5 (fun i => (own i).mono up3) (fun i => (lrows i).mono le5) lmem
    (fun x hx => (words x hx).mono (le4.trans le5)) hlleg
  have up4 := up3.trans le6
  split at hlegs
  · cases hlegs
  rename_i rightAfter rights _ s7 hrleg
  obtain ⟨vs7, nowR, _, le7, sound7, qrow, thereR, -⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    sound6 (fun i => (own i).mono up4) (fun i => (rrows i).mono le6) rmem readsL hrleg
  have up5 := up4.trans le7
  cases hlegs
  simp only at hp
  split at hp
  · cases hp
  rename_i zs s9 hrows
  obtain ⟨vs9, le9, sound9, zrows⟩ := Paths.factRows_holds sound7 (fun i => (regs i).mono up5)
    (fun c => (after c).mono (le4.trans (le5.trans (le6.trans le7)))) hrows
  have up7 := up5.trans le9
  cases hp
  -- what the contradiction says
  obtain ⟨none, facts', lframe', rframe'⟩ := checks_hold (l := nowL.regs) (r := nowR.regs) contradiction
    sound9.next sound9.families sound9.known
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (prow (.ofNat 5 i)).mono (le7.trans le9))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (qrow (.ofNat 5 i)).mono le9)
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (regs (.ofNat 5 i)).mono up7) zrows
  have backL : nowL.mem = s.mem ∧ Reaches c.left (c.parts s.regs) leftHead l leftHead nowL := by
    rcases thereL with back | ⟨g, hg, settles⟩
    · exact back
    · exact absurd (settles.mono (le7.trans le9))
        (none _ (List.mem_map_of_mem (List.mem_append_left _ hg)))
  have backR : nowR.mem = s.mem ∧ Reaches c.right (c.parts s.regs) rightHead r rightHead nowR := by
    rcases thereR with back | ⟨g, hg, settles⟩
    · exact back
    · exact absurd (settles.mono le9) (none _ (List.mem_map_of_mem (List.mem_append_right _ hg)))
  refine ⟨nowL, nowR, backL.2, backR.2, k + 1#32, ?_, backL.1, backR.1, facts', lframe', rframe'⟩
  have : k.toNat ≤ 2 ^ st.shift * k.toNat := Nat.le_mul_of_pos_left _ pos
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega), ← hk]
  congr 1
  simp
  omega

/-! ## Up to the loops -/

/--
Follows both sides from the first instruction to the start of their loops, each in at most `limit` steps. A side whose
loop starts with the first instruction is there at once. The row of `k` is that of `x0`.
-/
def startLegs (c : Claim) (leftHead rightHead limit : Nat) : Option Legs :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  match s.leg c.left c.memory leftHead 0 leftHead (if leftHead = 0 then c.left.length + 2 else 0) limit base [] with
  | none => none
  | some (p, lefts, reads, s) =>
    match s.leg c.right c.memory rightHead 0 rightHead (if rightHead = 0 then c.right.length + 2 else 0) limit
      base reads with
    | none => none
    | some (q, rights, reads, s) =>
      some ⟨fun _ => base 0, fun _ => base 0, base, base, p.row, q.row, lefts ++ rights, reads, s⟩

/--
What contradicts itself if the statement holds when both sides first get to the start of their loops, with no
step done.
-/
def startProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let base := (start 32 c.assume).row
  if leftHead < c.left.length ∧ rightHead < c.right.length then
    match startLegs c leftHead rightHead limit with
    | none => none
    | some legs =>
      match legs.s.rowsBy (Paths.factRow st base legs.now) (List.range st.facts.length) with
      | none => none
      | some (zs, s) =>
        some (checkProblem st base legs.leftAfter legs.rightAfter zs (legs.others.map (·.guard)) s.next s.families
          s.known)
  else none

/-- The rows at the start of the code, for an input that meets the conditions. -/
theorem start_regs {assume : List Cond} {s : RV32.State} (hr : ∀ cond ∈ assume, cond.Holds s.regs) :
    ∃ first, (Paths.ofState (start 32 assume)).Sound first ⟨[], fun _ _ => True⟩ ∧
      (∀ i : Reg, Puts first ((start 32 assume).row i.toNat) (read s.regs i)) ∧
      ∀ i : Reg, Puts first i.toNat (read s.regs i) := by
  obtain ⟨first, next, places, began⟩ := start_rows (width := 32) (bytes := []) (given := [])
    (holds := fun i => read s.regs (.ofNat 5 i)) hr (Nat.le_refl _) (fun i => by simp) (by simp) (by simp)
  refine ⟨first, Paths.ofState_sound next began, fun i => ?_, fun i => by simpa using places i.toNat i.isLt⟩
  rw [start_row i.isLt]
  simpa using places i.toNat i.isLt

theorem whole_holds {assume : List Cond} {st : Statement} (h : st.whole assume = true) {regs : Regs}
    (hr : ∀ cond ∈ assume, cond.Holds regs) :
    st.shift < 32 ∧ 2 ^ st.shift * ((read regs st.rounds).toNat / 2 ^ st.shift) = (read regs st.rounds).toNat := by
  obtain ⟨small, h⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨by simpa using small, Nat.mul_div_cancel' ?_⟩
  rcases Bool.or_eq_true_iff.1 h with zero | found
  · rw [Nat.eq_of_beq_eq_true zero]
    exact Nat.one_dvd _
  · obtain ⟨cond, mem, is⟩ := List.any_eq_true.1 found
    cases cond with
    | multipleOf r n =>
      simp only [Bool.and_eq_true, beq_iff_eq] at is
      obtain ⟨rfl, is⟩ := is
      exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true is)) (Nat.dvd_of_mod_eq_zero (hr _ mem))
    | _ => cases is

/--
If the empty clause follows from the clauses for the start, then both sides get to the start of their loops, and
the statement holds there with all steps still to go.
-/
theorem start_of_derived (c : Claim) (st : Statement) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (startProblem c st leftHead rightHead limit) room)
      (knownFalse (startProblem c st leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (steps : st.whole c.assume = true) (s : RV32.State)
    (hr : ∀ cond ∈ c.assume, cond.Holds s.regs) :
    ∃ l r, Reaches c.left (c.parts s.regs) 0 s leftHead l ∧ Reaches c.right (c.parts s.regs) 0 s rightHead r ∧
      st.Holds s ((read s.regs st.rounds).toNat / 2 ^ st.shift) l r := by
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
  unfold startProblem at hp
  simp only at hp
  split at hp
  case isFalse => cases hp
  rename_i heads
  split at hp
  · cases hp
  rename_i legs hlegs
  unfold startLegs at hlegs
  simp only at hlegs
  split at hlegs
  · cases hlegs
  rename_i p lefts reads s1 hlleg
  obtain ⟨vs1, nowL, insideL, le1, sound1, prow, thereL, readsL⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound0 own regs (fun _ h => absurd h List.not_mem_nil) hlleg
  split at hlegs
  · cases hlegs
  rename_i q rights _ s2 hrleg
  cases hlegs
  simp only at hp
  obtain ⟨vs2, nowR, insideR, le2, sound2, qrow, thereR, -⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound1 (fun i => (own i).mono le1) (fun i => (regs i).mono le1) readsL hrleg
  have up2 := le1.trans le2
  split at hp
  · cases hp
  rename_i zs s3 hrows
  obtain ⟨vs3, le3, sound3, zrows⟩ := Paths.factRows_holds (now := st.now s 0#32 _) sound2 (fun i => (regs i).mono up2)
    (fun c => by simpa [read_zero, st.now_zero s _ c] using (regs 0#5).mono up2) hrows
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
  exact ⟨nowL, nowR, hereL.2.2 heads.1, hereR.2.2 heads.2, 0#32, by simpa using (whole_holds steps hr).2, hereL.1,
    hereR.1, facts, lframe, rframe⟩

/-! ## After the loops -/

/--
What a contradiction means for the registers of two runs that come to the end of the code, if no run is anywhere else:
both return, and with the same.
-/
theorem agree_of_compare {c : Claim} {s l r nowL nowR : RV32.State} {fromL fromR : Nat} {p q : Rows}
    {others : List Place} {after : Paths} {vs : List Word} {course : Course}
    (contradiction : ∀ rows,
      (∀ f ∈ (compare 32 (counts c []) (others.map (·.guard)) p q after.next after.families after.known).families,
        f.Holds rows) →
      (∀ k ∈ (compare 32 (counts c []) (others.map (·.guard)) p q after.next after.families after.known).known,
        k.Holds rows) → False)
    (sound : after.Sound vs course) (prow : ∀ i : Reg, Puts vs (p i.toNat) (read nowL.regs i))
    (qrow : ∀ i : Reg, Puts vs (q i.toNat) (read nowR.regs i))
    (thereL : (Course.leg c.left (c.parts s.regs) fromL l).Here c.left.length nowL ∨
      ∃ x ∈ others, Settles vs x.guard true)
    (thereR : (Course.leg c.right (c.parts s.regs) fromR r).Here c.right.length nowR ∨
      ∃ x ∈ others, Settles vs x.guard true) (lmem : l.mem = s.mem) (rmem : r.mem = s.mem) :
    ∃ a b, Returns c.left (c.parts s.regs) a fromL l ∧ Returns c.right (c.parts s.regs) b fromR r ∧
      c.Agree s.regs a b := by
  obtain ⟨returned, same⟩ := compare_same contradiction sound.next sound.families sound.known
    (va := fun i => read nowL.regs (.ofNat 5 i)) (vb := fun i => read nowR.regs (.ofNat 5 i))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using prow (.ofNat 5 i))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using qrow (.ofNat 5 i))
  have away {P : Prop} (h : ∃ x ∈ others, Settles vs x.guard true) : P :=
    let ⟨_, hx, settles⟩ := h
    absurd settles (returned _ (List.mem_map_of_mem hx))
  have hereL := thereL.elim id away
  have hereR := thereR.elim id away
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

/--
What contradicts itself if both sides return with the same from the start of their loops, with all steps done
and the statement holding there.
-/
def finishProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  match s.calcImm base .srl (base st.rounds.toNat) (.ofNat 32 st.shift) with
  | none => none
  | some (kRow, s) =>
    let (now, s) := s.countsAtEnd st base kRow
    match s.side st false base now (fun _ => 0) with
    | none => none
    | some (lzs, s) =>
      match s.side st true base now (Rows.of lzs) with
      | none => none
      | some (rzs, s) =>
        match s.leg c.left c.memory leftHead leftHead c.left.length 0 limit (Rows.of lzs) [] with
        | none => none
        | some (p, lefts, reads, s) =>
          match s.leg c.right c.memory rightHead rightHead c.right.length 0 limit (Rows.of rzs) reads with
          | none => none
          | some (q, rights, _, s) =>
            some (compare 32 (counts c []) ((lefts ++ rights).map (·.guard)) p.row q.row s.next s.families s.known)

/--
If the empty clause follows from the clauses for the finish, then both sides return from the start of their loops
with the same, once the statement holds with no step to go.
-/
theorem finish_of_derived (c : Claim) (st : Statement) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (finishProblem c st leftHead rightHead limit) room)
      (knownFalse (finishProblem c st leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (small : st.shift < 32) (s : RV32.State)
    (hr : ∀ cond ∈ c.assume, cond.Holds s.regs) (l r : RV32.State) (holds : st.Holds s 0 l r) :
    ∃ a b, Returns c.left (c.parts s.regs) a leftHead l ∧ Returns c.right (c.parts s.regs) b rightHead r ∧
      c.Agree s.regs a b := by
  obtain ⟨k, hk, lmem, rmem, facts, lframe, rframe⟩ := holds
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
  unfold finishProblem at hp
  simp only at hp
  split at hp
  · cases hp
  rename_i kRow s0 hshift
  obtain ⟨vs0, le0, sound0, -, hkrow⟩ := Paths.calcImm_holds sound0 regs (regs st.rounds) hshift
  rw [srl_scaled small (by simpa using hk)] at hkrow
  obtain ⟨vsc, lec, sound0, now⟩ := Paths.countsAtEnd_holds (st := st) sound0 (fun i => (regs i).mono le0) hkrow
  have regs (i : Reg) := (regs i).mono (le0.trans lec)
  have own (i : Reg) := (own i).mono (le0.trans lec)
  split at hp
  · cases hp
  rename_i lzs s1 hlside
  obtain ⟨vs1, le1, sound1, -, lrows⟩ := Paths.side_holds (right := false) (l := l.regs) (r := r.regs) facts
    (by simpa using lframe) regs now (fun h => absurd h (by simp)) sound0 hlside
  simp only [Bool.false_eq_true, ite_false] at lrows
  split at hp
  · cases hp
  rename_i rzs s2 hrside
  obtain ⟨vs2, le2, sound2, -, rrows⟩ := Paths.side_holds (right := true) (l := l.regs) (r := r.regs) facts
    (by simpa using rframe) (fun i => (regs i).mono le1) (fun c => (now c).mono le1) (fun _ => lrows) sound1
    hrside
  simp only [ite_true] at rrows
  have up2 := le1.trans le2
  split at hp
  · cases hp
  rename_i p lefts reads s3 hlleg
  obtain ⟨vs3, nowL, -, le3, sound3, prow, thereL, readsL⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound2 (fun i => (own i).mono up2) (fun i => (lrows i).mono le2) (fun _ h => absurd h List.not_mem_nil) hlleg
  split at hp
  · cases hp
  rename_i q rights _ s4 hrleg
  obtain ⟨vs4, nowR, -, le4, sound4, qrow, thereR, -⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound3 (fun i => (own i).mono (up2.trans le3)) (fun i => (rrows i).mono le3) (by rw [rmem, ← lmem]; exact readsL)
    hrleg
  cases hp
  exact agree_of_compare contradiction sound4 (fun i => (prow i).mono le4) qrow
    (thereL.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_left _ hq, settles.mono le4⟩)
    (thereR.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_right _ hq, settles⟩) lmem rmem

/-! ## Behind a check for no steps -/

/-
A compiler puts the test at the end of the loop, and a check in front that returns if there is nothing to do. Such a
side has no place that every run comes to with no step done. So the sides meet for the first time when one step is
done, and an input that asks for no step has a problem of its own, in which no side gets to its loop.
-/

/--
Follows both sides from the first instruction until one step is done, each in at most `limit` steps for a leg. `more`
says how many more times each side comes to `leftHead` and `rightHead` after the first time until then.
-/
def enterLegs (c : Claim) (st : Statement) (more : Nat × Nat) (leftHead rightHead limit : Nat) : Option Legs :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.ofState t
  match s.calc base .sltu (base 0) (base st.rounds.toNat) with
  | none => none
  | some (some', s) =>
    match (s.knowing some' 1#32).counts st base (base 0) with
    | none => none
    | some (counts, s) =>
      let s := (s.knowing (counts.now .forward) 0#32).knowing (counts.now .backward) 0#32
      match s.leg c.left c.memory leftHead 0 leftHead (if leftHead = 0 then c.left.length + 2 else 0) limit base
        counts.reads with
      | none => none
      | some (p, lefts, reads, s) =>
        match Paths.legs c.left c.memory leftHead limit more.1 p.row reads s with
        | none => none
        | some (left, lefts', reads, s) =>
          match s.leg c.right c.memory rightHead 0 rightHead (if rightHead = 0 then c.right.length + 2 else 0) limit
            base reads with
          | none => none
          | some (q, rights, reads, s) =>
            match Paths.legs c.right c.memory rightHead limit more.2 q.row reads s with
            | none => none
            | some (right, rights', reads, s) =>
              some ⟨counts.now, counts.after, base, base, left, right, (lefts ++ lefts') ++ (rights ++ rights'), reads,
                s⟩

/-- What contradicts itself if the statement holds when both sides have done one step, for inputs that ask for one. -/
def enterProblem (c : Claim) (st : Statement) (more : Nat × Nat) (leftHead rightHead limit : Nat) : Option Problem :=
  let base := (start 32 c.assume).row
  if leftHead < c.left.length ∧ rightHead < c.right.length then
    match enterLegs c st more leftHead rightHead limit with
    | none => none
    | some legs =>
      match legs.s.rowsBy (Paths.factRow st base legs.after) (List.range st.facts.length) with
      | none => none
      | some (zs, s) =>
        some (checkProblem st base legs.leftAfter legs.rightAfter zs (legs.others.map (·.guard)) s.next s.families
          s.known)
  else none

/--
If the empty clause follows from the clauses for the first step, then both sides do it, and the statement holds after
it, for every input that asks for a step.
-/
theorem enter_of_derived (c : Claim) (st : Statement) (more : Nat × Nat) (leftHead rightHead limit room : Nat)
    (last : Derived (clauses (enterProblem c st more leftHead rightHead limit) room)
      (knownFalse (enterProblem c st more leftHead rightHead limit)))
    (h : Nat.beq last.clause 0 = true) (small : st.shift < 32) (s : RV32.State)
    (hr : ∀ cond ∈ c.assume, cond.Holds s.regs) (n : Nat)
    (total : 2 ^ st.shift * (n + 1) = (read s.regs st.rounds).toNat) :
    ∃ l r, Reaches c.left (c.parts s.regs) 0 s leftHead l ∧ Reaches c.right (c.parts s.regs) 0 s rightHead r ∧
      st.Holds s n l r := by
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
  have x0 : Puts first ((start 32 c.assume).row 0) 0#32 := by simpa [read_zero] using regs 0#5
  unfold enterProblem at hp
  simp only at hp
  split at hp
  case isFalse => cases hp
  rename_i heads
  split at hp
  · cases hp
  rename_i legs hlegs
  unfold enterLegs at hlegs
  simp only at hlegs
  split at hlegs
  · cases hlegs
  rename_i below s1 hcalc
  obtain ⟨vs1, le1, sound1, -, hbelow⟩ := Paths.calc_holds sound0 regs x0 (regs st.rounds) hcalc
  have lt : (0#32).ult (read s.regs st.rounds) = true := by
    have : 0 < 2 ^ st.shift * (n + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos n)
    simp only [BitVec.ult, decide_eq_true_eq]
    simpa [← total] using this
  have sound1 := Paths.knowing_holds sound1 (w := 1#32) (by simpa [Op.eval, lt] using hbelow)
  split at hlegs
  · cases hlegs
  rename_i counts sc hcounts
  obtain ⟨vsc, lec, soundc, -, now, after, words⟩ := Paths.counts_holds sound1 (fun i => (regs i).mono le1)
    (x0.mono le1) small (n := n) (by simpa using total) hcounts
  have up1 := le1.trans lec
  have soundc := Paths.knowing_holds (Paths.knowing_holds soundc (w := 0#32)
    (st.now_zero s (n + 1) .forward ▸ now .forward)) (w := 0#32) (st.now_zero s (n + 1) .backward ▸ now .backward)
  split at hlegs
  · cases hlegs
  rename_i p lefts reads s2 hlleg
  obtain ⟨vs2, nowL, insideL, le2, sound2, prow, thereL, readsL⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    soundc (fun i => (own i).mono up1) (fun i => (regs i).mono up1) words hlleg
  split at hlegs
  · cases hlegs
  rename_i left lefts' reads' s3 hllegs
  -- a run that is not there goes on from the same registers here, with the memory of the start
  obtain ⟨vs3, endL, _, le3, sound3, lrow, thereL', readsL⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    (l := ⟨nowL.regs, s.mem⟩) sound2 (fun i => (own i).mono (up1.trans le2)) prow rfl readsL hllegs
  have up3 := up1.trans (le2.trans le3)
  split at hlegs
  · cases hlegs
  rename_i q rights _ s4 hrleg
  obtain ⟨vs4, nowR, insideR, le4, sound4, qrow, thereR, readsR⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound3 (fun i => (own i).mono up3) (fun i => (regs i).mono up3) readsL hrleg
  split at hlegs
  · cases hlegs
  rename_i right rights' _ s5 hrlegs
  obtain ⟨vs5, endR, _, le5, sound5, rrow, thereR', -⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    (l := ⟨nowR.regs, s.mem⟩) sound4 (fun i => (own i).mono (up3.trans le4)) qrow rfl readsR hrlegs
  have up5 := up3.trans (le4.trans le5)
  cases hlegs
  simp only at hp
  split at hp
  · cases hp
  rename_i zs s6 hrows
  obtain ⟨vs6, le6, sound6, zrows⟩ := Paths.factRows_holds sound5 (fun i => (regs i).mono up5)
    (fun c => (after c).mono (le2.trans (le3.trans (le4.trans le5)))) hrows
  cases hp
  obtain ⟨none, facts, lframe, rframe⟩ := checks_hold (l := endL.regs) (r := endR.regs) contradiction
    sound6.next sound6.families sound6.known
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (lrow (.ofNat 5 i)).mono (le4.trans (le5.trans le6)))
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (rrow (.ofNat 5 i)).mono le6)
    (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (regs (.ofNat 5 i)).mono (up5.trans le6)) zrows
  have away {q : Place} {vs : List Word} (settles : Settles vs q.guard true) (le : vs <+: vs6)
      (mem : q ∈ (lefts ++ lefts') ++ (rights ++ rights')) : False :=
    none _ (List.mem_map_of_mem mem) (settles.mono le)
  have toL : endL.mem = s.mem ∧ Reaches c.left (c.parts s.regs) 0 s leftHead endL := by
    rcases thereL with here | ⟨q, hq, settles⟩
    · rcases thereL' with ⟨mem, reaches⟩ | ⟨q, hq, settles⟩
      · have same : (⟨nowL.regs, s.mem⟩ : RV32.State) = nowL := by rw [← here.1]
        exact ⟨mem, (here.2.2 heads.1).trans (same ▸ reaches)⟩
      · exact (away settles (le4.trans (le5.trans le6)) (by simp [hq])).elim
    · exact (away settles (le3.trans (le4.trans (le5.trans le6))) (by simp [hq])).elim
  have toR : endR.mem = s.mem ∧ Reaches c.right (c.parts s.regs) 0 s rightHead endR := by
    rcases thereR with here | ⟨q, hq, settles⟩
    · rcases thereR' with ⟨mem, reaches⟩ | ⟨q, hq, settles⟩
      · have same : (⟨nowR.regs, s.mem⟩ : RV32.State) = nowR := by rw [← here.1]
        exact ⟨mem, (here.2.2 heads.2).trans (same ▸ reaches)⟩
      · exact (away settles le6 (by simp [hq])).elim
    · exact (away settles (le5.trans le6) (by simp [hq])).elim
  refine ⟨endL, endR, toL.2, toR.2, 0#32 + 1#32, ?_, toL.1, toR.1, facts, lframe, rframe⟩
  rw [← total]
  congr 1
  simp
  omega

/--
What contradicts itself if both sides return with the same for an input that asks for no step. `leftBack` and
`rightBack` are instructions that no such run comes to, each on every way round the loop of its side.
-/
def noneProblem (c : Claim) (st : Statement) (leftBack rightBack limit : Nat) : Option Problem :=
  let t := start 32 c.assume
  let base := t.row
  let s := (Paths.ofState t).knowing (base st.rounds.toNat) 0#32
  match s.leg c.left c.memory leftBack 0 c.left.length (if leftBack = 0 then c.left.length + 2 else 0) limit base []
    with
  | none => none
  | some (p, lefts, reads, s) =>
    match s.leg c.right c.memory rightBack 0 c.right.length (if rightBack = 0 then c.right.length + 2 else 0) limit base
      reads with
    | none => none
    | some (q, rights, _, s) =>
      some (compare 32 (counts c []) ((lefts ++ rights).map (·.guard)) p.row q.row s.next s.families s.known)

/-- If the empty clause follows from the clauses for no step, then both sides return with the same for such an input. -/
theorem none_of_derived (c : Claim) (st : Statement) (leftBack rightBack limit room : Nat)
    (last : Derived (clauses (noneProblem c st leftBack rightBack limit) room)
      (knownFalse (noneProblem c st leftBack rightBack limit)))
    (h : Nat.beq last.clause 0 = true) (s : RV32.State) (hr : ∀ cond ∈ c.assume, cond.Holds s.regs)
    (zero : (read s.regs st.rounds).toNat = 0) :
    ∃ a b, Returns c.left (c.parts s.regs) a 0 s ∧ Returns c.right (c.parts s.regs) b 0 s ∧ c.Agree s.regs a b := by
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
  have sound0 := Paths.knowing_holds sound0 (w := 0#32)
    (BitVec.eq_of_toNat_eq (y := 0#32) (by simpa using zero) ▸ regs st.rounds)
  unfold noneProblem at hp
  simp only at hp
  split at hp
  · cases hp
  rename_i p lefts reads s1 hlleg
  obtain ⟨vs1, nowL, -, le1, sound1, prow, thereL, readsL⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound0 own regs (fun _ h => absurd h List.not_mem_nil) hlleg
  split at hp
  · cases hp
  rename_i q rights _ s2 hrleg
  obtain ⟨vs2, nowR, -, le2, sound2, qrow, thereR, -⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound1 (fun i => (own i).mono le1) (fun i => (regs i).mono le1) readsL hrleg
  cases hp
  exact agree_of_compare contradiction sound2 (fun i => (prow i).mono le2) qrow
    (thereL.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_left _ hq, settles.mono le2⟩)
    (thereR.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_right _ hq, settles⟩) rfl rfl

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
    (hlast : Nat.beq last.clause 0 = true) (steps : st.whole c.assume = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s allows => ?_⟩
  have hr := allows.1
  obtain ⟨l, r, toL, toR, holds⟩ := start_of_derived c st leftHead rightHead limit startRoom first hfirst steps s hr
  have small := (whole_holds steps hr).1
  obtain ⟨a, b, ha, hb, agree⟩ := Returns.together (holds := fun n l r => st.Holds s n l r)
    (agree := c.Agree s.regs) (round_of_derived c st leftHead rightHead limit roundRoom round hround small s hr)
    (finish_of_derived c st leftHead rightHead limit finishRoom last hlast small s hr) _ l r holds
  exact ⟨a, b, Returns.of_reaches toL ha, Returns.of_reaches toR hb, agree⟩

/--
The theorem behind a proof of two loops in step where a side has its loop behind a check for no steps. It takes four
answers of the solver: for no step, for the first one, for a round, and for the finish.
-/
theorem equivalent_of_rounds_behind_check (c : Claim) (st : Statement) (more : Nat × Nat)
    (leftHead rightHead leftBack rightBack limit : Nat) (input : RV32.State) (allowed : c.Allows input)
    (noneRoom startRoom roundRoom finishRoom : Nat)
    (none : Derived (clauses (noneProblem c st leftBack rightBack limit) noneRoom)
      (knownFalse (noneProblem c st leftBack rightBack limit)))
    (hnone : Nat.beq none.clause 0 = true)
    (first : Derived (clauses (enterProblem c st more leftHead rightHead limit) startRoom)
      (knownFalse (enterProblem c st more leftHead rightHead limit)))
    (hfirst : Nat.beq first.clause 0 = true)
    (round : Derived (clauses (roundProblem c st leftHead rightHead limit) roundRoom)
      (knownFalse (roundProblem c st leftHead rightHead limit)))
    (hround : Nat.beq round.clause 0 = true)
    (last : Derived (clauses (finishProblem c st leftHead rightHead limit) finishRoom)
      (knownFalse (finishProblem c st leftHead rightHead limit)))
    (hlast : Nat.beq last.clause 0 = true) (steps : st.whole c.assume = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s allows => ?_⟩
  have hr := allows.1
  obtain ⟨small, total⟩ := whole_holds steps hr
  cases count : (read s.regs st.rounds).toNat / 2 ^ st.shift with
  | zero =>
    exact none_of_derived c st leftBack rightBack limit noneRoom none hnone s hr (by rw [← total, count, Nat.mul_zero])
  | succ n =>
    obtain ⟨l, r, toL, toR, holds⟩ := enter_of_derived c st more leftHead rightHead limit startRoom first hfirst small s
      hr n (by rw [← total, count])
    obtain ⟨a, b, ha, hb, agree⟩ := Returns.together (holds := fun n l r => st.Holds s n l r)
      (agree := c.Agree s.regs) (round_of_derived c st leftHead rightHead limit roundRoom round hround small s hr)
      (finish_of_derived c st leftHead rightHead limit finishRoom last hlast small s hr) _ l r holds
    exact ⟨a, b, Returns.of_reaches toL ha, Returns.of_reaches toR hb, agree⟩

end Matchmark.Prove.Sat
