/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Statement
import Matchmark.Prove.Loops
import Matchmark.Prove.Sat.Stores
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

Both sides start each problem with the same memory. A side keeps a list of its stores, and a load behind them gets what
they left there (`Sat/Stores.lean`). At the end the clauses also compare one byte of memory at an address that can be
any, so memory is the same on both sides again. If no code stores, it is still as at the start of the code.

`equivalent_of_rounds` and `equivalent_of_rounds_behind_check` are the theorems behind such a proof. A statement that is
wrong only leaves clauses without a contradiction.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32
open InStep (Expr Statement Linear Count Now)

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

/-- What the code did with memory: its loads, with what was in memory at the start, and its stores since then. -/
structure Seen where
  reads : List Read := []
  /-- the newest first -/
  writes : List Write := []

/-- Memory was `first` at the start, and is `m` now. -/
def Seen.Holds (vs : List Word) (first m : Mem) (x : Seen) : Prop :=
  (∀ y ∈ x.reads, y.Holds vs first) ∧ Stored vs first x.writes m

theorem Seen.Holds.mono {vs vs' : List Word} {first m : Mem} {x : Seen} (h : x.Holds vs first m) (le : vs <+: vs') :
    x.Holds vs' first m := ⟨fun y hy => (h.1 y hy).mono le, h.2.mono le⟩

/-- With no step done. -/
theorem Seen.Holds.start {vs : List Word} {m : Mem} {reads : List Read} (h : ∀ y ∈ reads, y.Holds vs m) :
    Seen.Holds vs m m { reads } := ⟨h, rfl⟩

/-- What the other side starts with, from the same memory: the loads, and no stores. -/
def Seen.again (x : Seen) : Seen := { reads := x.reads }

theorem Seen.Holds.again {vs : List Word} {first m : Mem} {x : Seen} (h : x.Holds vs first m) :
    x.again.Holds vs first first := ⟨h.1, rfl⟩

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
the claim allows it, the rows after it, and the new load. What was there at the start is a new row, and what the load
gets comes from it and the stores since then.
-/
def Paths.reading (s : Paths) (memory : List Part) (row : Rows) (op : Load) (rd rs1 : Reg) (offset : Word)
    (seen : Seen) : Option (Lit × Rows × Read × Paths) :=
  (s.addressRow row rs1 offset).bind fun (a, s) =>
  (s.inParts row rs1 offset op.size memory).bind fun (inside, s) =>
    let (hit, s) := s.zeros a inside op.size.log2
    let (w, s) := s.fresh
    let x : Read := ⟨a, w, op.size⟩
    (s.sameReads row x seen.reads).bind fun s =>
    (s.behindAll row a op.size w seen.writes).bind fun (z, s) =>
    (s.loaded row op rd z).map fun (row, s) => (hit, row, x, s)

/--
A store of `op` to `rs1 + offset`: a literal that is true only if the claim allows it, and the row of the address.
-/
def Paths.storing (s : Paths) (memory : List Part) (row : Rows) (op : Store) (rs1 : Reg) (offset : Word) :
    Option (Lit × Nat × Paths) :=
  (s.addressRow row rs1 offset).bind fun (a, s) =>
  (s.inParts row rs1 offset op.size (memory.filter (·.access != .read))).map fun (inside, s) =>
    let (hit, s) := s.zeros a inside op.size.log2
    (hit, a, s)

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
    {seen : Seen} {hit : Lit} {x : Read} {first m : Mem} (sound : s.Sound vs course)
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (earlier : seen.Holds vs first m) (h : s.reading memory row op rd rs1 offset seen = some (hit, row', x, s')) :
    ∃ vs' value, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Settles vs' hit value ∧
      (∀ i : Reg, Puts vs' (row' i.toNat)
        (read (write r rd (op.extend (readMem m (read r rs1 + offset) op.size))) i)) ∧
      (∀ k, 32 ≤ k → row' k = row k) ∧
      (value = true → allowed (memory.map (·.region start.regs)) (read r rs1 + offset) op.size false = true) ∧
      ∀ y ∈ x :: seen.reads, y.Holds vs' first := by
  simp only [Paths.reading] at h
  obtain ⟨⟨a, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨inside, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s4, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨z, s5⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨row6, s6⟩, h6, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  obtain ⟨vs1, le1, sound1, same1, ha⟩ := Paths.addressRow_holds sound regs h1
  obtain ⟨vs2, v2, le2, sound2, same2, hin, inside2⟩ := Paths.inParts_holds (start := start) sound1
    (fun i => (began i).mono le1) (fun i => (regs i).mono le1) h2
  have le12 := le1.trans le2
  obtain ⟨vs3, le3, sound3, same3, hzero⟩ := Paths.zeros_holds sound2 hin (ha.mono le2)
    (show op.size.log2 ≤ 32 by cases op <;> decide)
  have le13 := le12.trans le3
  let v := readMem first (read r rs1 + offset) op.size
  obtain ⟨sound4, same4, hw⟩ := Paths.fresh_holds sound3 v
  have le4 : vs3 <+: vs3 ++ [v] := List.prefix_append ..
  have le14 := le13.trans le4
  have hx : Read.Holds (vs3 ++ [v]) first ⟨a, (s2.zeros a inside op.size.log2).2.fresh.1, op.size⟩ :=
    ⟨_, (ha.mono (le2.trans (le3.trans le4))), hw⟩
  obtain ⟨vs5, le5, sound5, same5⟩ := Paths.sameReads_holds (row := row) (r := r) sound4
    (fun i => (regs i).mono le14) hx (fun y hy => (earlier.1 y hy).mono le14) h4
  have le15 := le14.trans le5
  obtain ⟨vs6, le6, sound6, same6, hz⟩ := Paths.behindAll_holds sound5 (fun i => (regs i).mono le15)
    (show op.size = 1 ∨ op.size = 2 ∨ op.size = 4 by cases op <;> simp [Load.size])
    (ha.mono (le2.trans (le3.trans (le4.trans le5)))) (hw.mono le5) (earlier.2.mono le15) h5
  have le16 := le15.trans le6
  obtain ⟨vs7, le7, sound7, same7, rows7, behind⟩ := Paths.loaded_holds sound6 (fun i => (regs i).mono le16) hz h6
  have rest := le5.trans (le6.trans le7)
  refine ⟨vs7, _, le14.trans rest, sound7, ?_, hzero.mono (le4.trans rest), rows7, behind, fun hv => ?_,
    fun y hy => ?_⟩
  · rw [same7, same6, same5, same4, same3, same2, same1]
  · obtain ⟨on, al⟩ := Bool.and_eq_true_iff.1 hv
    obtain ⟨q, hq, has⟩ := inside2 on
    rw [Load.size_pow] at al
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map]
    refine ⟨of_decide_eq_true al, _, ⟨q, hq, rfl⟩, by simpa using has⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact hx.mono rest
    · exact (earlier.1 y hy).mono (le14.trans rest)

theorem Store.size_pow (op : Store) : 2 ^ op.size.log2 = op.size := by
  cases op <;> rfl

theorem Paths.storing_holds {memory : List Part} {op : Store} {rs1 : Reg} {offset : Word} {hit : Lit} {a : Nat}
    (sound : s.Sound vs course) (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i))
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (h : s.storing memory row op rs1 offset = some (hit, a, s')) :
    ∃ vs' value, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Settles vs' hit value ∧
      Puts vs' a (read r rs1 + offset) ∧
      (value = true → allowed (memory.map (·.region start.regs)) (read r rs1 + offset) op.size true = true) := by
  simp only [Paths.storing] at h
  obtain ⟨⟨a', s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨inside, s2⟩, h2, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  obtain ⟨vs1, le1, sound1, same1, ha⟩ := Paths.addressRow_holds sound regs h1
  obtain ⟨vs2, v2, le2, sound2, same2, hin, inside2⟩ := Paths.inParts_holds (start := start) sound1
    (fun i => (began i).mono le1) (fun i => (regs i).mono le1) h2
  obtain ⟨vs3, le3, sound3, same3, hzero⟩ := Paths.zeros_holds sound2 hin (ha.mono le2)
    (show op.size.log2 ≤ 32 by cases op <;> decide)
  refine ⟨vs3, _, le1.trans (le2.trans le3), sound3, same3.trans (same2.trans same1), hzero, ha.mono (le2.trans le3),
    fun hv => ?_⟩
  obtain ⟨on, al⟩ := Bool.and_eq_true_iff.1 hv
  obtain ⟨q, hq, has⟩ := inside2 on
  obtain ⟨hq, writable⟩ := List.mem_filter.1 hq
  rw [Store.size_pow] at al
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map]
  exact ⟨of_decide_eq_true al, _, ⟨q, hq, rfl⟩, has, writable⟩

end Reads

/--
What the rows are about on the way of one side from instruction `from'` in state `l`: a state that the code gets to
from there, with memory `m`. Behind the last instruction it has returned.
-/
def Course.leg (code : List Encoded) (parts : List Region) (from' : Nat) (l : RV32.State) (m : Mem) : Course :=
  ⟨[], fun index now => now.mem = m ∧
    (index = code.length → Returns code parts ⟨read now.regs 1#5 &&& 0xfffffffe#32, now.regs, now.mem⟩ from' l) ∧
    (index < code.length → Reaches code parts from' l index now)⟩

theorem Course.leg_follows (code : List Encoded) (parts : List Region) (from' : Nat) (l : RV32.State) (m : Mem) :
    (Course.leg code parts from' l m).Follows code parts where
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

/-- The places, each only if the literal is false. -/
def Paths.unless (l : Lit) : List Place → Paths → List Place × Paths
  | [], s => ([], s)
  | q :: qs, s =>
    let (g, s) := s.both q.guard l.flip
    let (qs, s) := s.unless l qs
    ({ q with guard := g } :: qs, s)

/--
One step at the first of the open places. A load gets a row of its own for its number, and a literal that is true
only if the claim allows it; if that is false, the place goes to `nowhere`. A store gets such a literal too, and goes
on the list of stores with a literal that is true if the run is there and does it. All other places are for runs that
do not. Other instructions are done by `Paths.step`, without cells of memory.
-/
def Paths.legStep (code : List Encoded) (at' : Index (Encoded × Nat)) (memory : List Part) (order : Option Order)
    (seen : Seen) (s : Paths) : Option (Paths × Seen) :=
  match s.places with
  | [] => none
  | p :: rest =>
    match (at'.find p.index).bind Encoded.decode with
    | some (.load op rd rs1 offset) =>
      bif Nat.blt (p.index + 1) code.length then
        match ({ s with places := rest } : Paths).reading memory p.row op rd rs1 offset seen with
        | none => none
        | some (hit, row, x, s) =>
          let (there, s) := s.both p.guard hit
          let (miss, s) := s.both p.guard hit.flip
          some ((s.leave code order { p with guard := miss }).arrive order emptyLayout.width
            { p with index := p.index + 1, guard := there, row }, { seen with reads := x :: seen.reads })
      else none
    | some (.store op rs1 rs2 offset) =>
      bif Nat.blt (p.index + 1) code.length then
        match ({ s with places := [] } : Paths).storing memory p.row op rs1 offset with
        | none => none
        | some (hit, a, s) =>
          let (there, s) := s.both p.guard hit
          let (miss, s) := s.both p.guard hit.flip
          let (others, s) := s.unless there rest
          some ((({ s with places := others } : Paths).leave code order { p with guard := miss }).arrive order
            emptyLayout.width { p with index := p.index + 1, guard := there },
            { seen with writes := ⟨there, a, p.row rs2.toNat, op⟩ :: seen.writes })
      else none
    | _ => (s.step code at' emptyLayout order).map (·, seen)

/-- Goes on until the first open place has its turn behind the last instruction, for at most `limit` steps. -/
def Paths.legFollow (code : List Encoded) (at' : Index (Encoded × Nat)) (memory : List Part) (order : Option Order) :
    Nat → Seen → Paths → Option (Paths × Seen)
  | 0, seen, s => some (s, seen)
  | limit + 1, seen, s =>
    match s.places with
    | [] => none
    | p :: _ =>
      if code.length ≤ p.turn then some (s, seen)
      else
        match s.legStep code at' memory order seen with
        | none => none
        | some (s, seen) => s.ready (legFollow code at' memory order limit seen)

section Legs

variable {code : List Encoded} {memory : List Part} {start l : RV32.State} {from' : Nat} {s s' : Paths}
  {vs : List Word} {seen seen' : Seen} {course : Course} {first m : Mem}

/--
If memory is another one only when the literal is true, then the other places have it right in both cases: none of them
is open with the new memory.
-/
theorem Paths.unless_holds {parts : List Region} {m' : Mem} {l' : Lit} {there : Bool}
    (hm : there = false → m' = m) : ∀ {qs : List Place} {s : Paths} {vs : List Word}, s.Sound vs course →
      Settles vs l' there → (∀ q ∈ qs, ∃ here now, q.Holds vs (Course.leg code parts from' l m) here now) →
      ∃ vs', vs <+: vs' ∧ (s.unless l' qs).2.Sound vs' course ∧
        (∀ q ∈ (s.unless l' qs).1, ∃ here now, q.Holds vs' (Course.leg code parts from' l m') here now) ∧
        (there = false → (∃ q ∈ qs, ∃ now, q.Holds vs (Course.leg code parts from' l m) true now) →
          ∃ q ∈ (s.unless l' qs).1, ∃ now, q.Holds vs' (Course.leg code parts from' l m') true now) := by
  intro qs
  induction qs with
  | nil =>
    intro s vs sound _ _
    exact ⟨vs, List.prefix_rfl, sound, fun _ h => absurd h List.not_mem_nil,
      fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons q qs ih =>
    intro s vs sound hl holds
    obtain ⟨here, now, hq⟩ := holds q (.head _)
    obtain ⟨vs1, le1, sound1, -, hboth⟩ := Paths.both_holds sound hq.guard hl.flip
    obtain ⟨vs2, le2, sound2, holds2, open2⟩ := ih sound1 (hl.mono le1) fun q hq =>
      let ⟨here, now, h⟩ := holds q (.tail _ hq)
      ⟨here, now, h.mono le1⟩
    have moved : Place.Holds { q with guard := (s.both q.guard l'.flip).1 } vs2 (Course.leg code parts from' l m')
        (here && !there) now := by
      refine ⟨fun h => ?_, hboth.mono le2, fun i hi => (hq.row i hi).mono (le1.trans le2)⟩
      obtain ⟨h, no⟩ := Bool.and_eq_true_iff.1 h
      rw [hm (by simpa using no)]
      exact hq.run h
    refine ⟨vs2, le1.trans le2, sound2, fun x hx => ?_, fun no ⟨x, hx, now', h⟩ => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, moved⟩
      · exact holds2 x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨_, .head _, now, ?_⟩
        rw [hq.guard.unique h.guard, no] at moved
        exact moved
      · obtain ⟨y, hy, h⟩ := open2 no ⟨x, hx, now', h.mono le1⟩
        exact ⟨y, .tail _ hy, h⟩

theorem Paths.legStep_holds {order : Option Order}
    (sound : s.Sound vs (Course.leg code (memory.map (·.region start.regs)) from' l m))
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (earlier : seen.Holds vs first m)
    (h : s.legStep code (lines code) memory order seen = some (s', seen')) :
    ∃ vs' m', vs <+: vs' ∧ s'.Sound vs' (Course.leg code (memory.map (·.region start.regs)) from' l m') ∧
      (s.Open vs (Course.leg code (memory.map (·.region start.regs)) from' l m) →
        s'.Open vs' (Course.leg code (memory.map (·.region start.regs)) from' l m')) ∧ seen'.Holds vs' first m' := by
  have follows (m : Mem) := Course.leg_follows code (memory.map (·.region start.regs)) from' l m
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
        have sound0 : s0.Sound vs (Course.leg code (memory.map (·.region start.regs)) from' l m) :=
          ⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
            fun q hq => sound.places q (hs ▸ .tail _ hq)⟩
        have others : s.Open vs (Course.leg code (memory.map (·.region start.regs)) from' l m) →
            here = true ∨ s0.Open vs (Course.leg code (memory.map (·.region start.regs)) from' l m) := by
          rintro ⟨q, hq, _, there⟩
          rw [hs] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact .inl (hp.guard.unique there.guard)
          · exact .inr ⟨q, hq, _, there⟩
        have regs (i : Reg) : Puts vs (p.row i.toNat) (read now.regs i) :=
          held_reg [] now i ▸ hp.row i.toNat (by simp [Course.leg, i.isLt])
        obtain ⟨vs1, value, le1, sound1, same1, hhit, rows, -, ok, reads1⟩ :=
          Paths.reading_holds sound0 began regs earlier hq
        obtain ⟨vs2, le2, sound2, same2, hthere⟩ := both_holds sound1 (hp.guard.mono le1) hhit
        have le := le1.trans le2
        obtain ⟨vs3, le3, sound3, same3, hmiss⟩ := both_holds sound2 (hp.guard.mono le) (hhit.mono le2).flip
        have le := le.trans le3
        have missed : Place.Holds { p with guard := ((s1.both p.guard hit).2.both p.guard hit.flip).1 } vs3
            (Course.leg code (memory.map (·.region start.regs)) from' l m) (here && !value) now :=
          ⟨fun h => hp.run (Bool.and_eq_true_iff.1 h).1, hmiss, (hp.mono le).row⟩
        have ⟨sound4, open4⟩ := leave_holds (order := order) (follows m) sound3 missed
        let now' : RV32.State :=
          ⟨write now.regs rd (op.extend (readMem m (read now.regs rs1 + offset) op.size)), m⟩
        have there : Place.Holds { p with index := p.index + 1, guard := (s1.both p.guard hit).1, row } vs3
            (Course.leg code (memory.map (·.region start.regs)) from' l m) (here && value) now' := by
          refine ⟨fun h => ?_, hthere.mono le3,
            holds_rows (fun i => (rows i).mono (le2.trans le3)) (fun _ _ _ h => by simp [Course.leg] at h)⟩
          have ⟨h, on⟩ := Bool.and_eq_true_iff.1 h
          have at' := hp.run h
          have step : RV32.step code (memory.map (·.region start.regs)) p.index now =
              some (.at (p.index + 1) now') := by
            simp only [RV32.step, hd]
            rw [ite_eq_left_of_eq_true _ _ (eq_true (ok on)), at'.1]
          exact (follows m).step at' (by omega) hnext step fun _ _ => (congrFun at'.1 _).symm
        obtain ⟨vs4, le4, sound5, open5⟩ := arrive_holds (order := order) sound4 rfl there
        refine ⟨vs4, m, le.trans le4, sound5, fun h => open5 ?_,
          fun y hy => (reads1 y hy).mono (le2.trans (le3.trans le4)), earlier.2.mono (le.trans le4)⟩
        rcases others h with rfl | h
        · cases value with
          | true => exact .inl rfl
          | false => exact .inr (open4 (.inl rfl))
        · exact .inr (open4 (.inr (h.mono le (same3.trans (same2.trans same1)))))
    · rename_i op rs1 rs2 offset hd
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
      · rename_i hit a s1 hq
        cases h
        obtain ⟨here, now, hp⟩ := sound.places p (hs ▸ .head _)
        have regs (i : Reg) : Puts vs (p.row i.toNat) (read now.regs i) :=
          held_reg [] now i ▸ hp.row i.toNat (by simp [Course.leg, i.isLt])
        -- the clauses so far say nothing about places, so they hold for any memory
        have sound0 : Paths.Sound { s with places := [] } vs ⟨[], fun _ _ => True⟩ :=
          ⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
            fun _ hq => absurd hq List.not_mem_nil⟩
        obtain ⟨vs1, value, le1, sound1, -, hhit, ha, ok⟩ := Paths.storing_holds sound0 began regs hq
        obtain ⟨vs2, le2, sound2, -, hthere⟩ := both_holds sound1 (hp.guard.mono le1) hhit
        have le := le1.trans le2
        obtain ⟨vs3, le3, sound3, -, hmiss⟩ := both_holds sound2 (hp.guard.mono le) (hhit.mono le2).flip
        have le := le.trans le3
        let m' := if (here && value) = true then
          writeMem m (read now.regs rs1 + offset) (read now.regs rs2) op.size else m
        have kept (h : (here && value) = false) : m' = m := by simp only [m', h, Bool.false_eq_true, ite_false]
        obtain ⟨vs4, le4, sound4, holds4, open4⟩ := Paths.unless_holds (code := code) (from' := from') (l := l)
          (parts := memory.map (·.region start.regs)) (qs := rest) kept sound3 (hthere.mono le3) fun q hq =>
            let ⟨here, now, h⟩ := sound.places q (hs ▸ .tail _ hq)
            ⟨here, now, h.mono le⟩
        have le := le.trans le4
        have sound4 : Paths.Sound { (((s1.both p.guard hit).2.both p.guard hit.flip).2.unless
            (s1.both p.guard hit).1 rest).2 with places := (((s1.both p.guard hit).2.both p.guard hit.flip).2.unless
            (s1.both p.guard hit).1 rest).1 } vs4 (Course.leg code (memory.map (·.region start.regs)) from' l m') :=
          ⟨sound4.next, sound4.families, sound4.known, sound4.results, sound4.sums, sound4.facts, holds4⟩
        have missed : Place.Holds { p with guard := ((s1.both p.guard hit).2.both p.guard hit.flip).1 } vs4
            (Course.leg code (memory.map (·.region start.regs)) from' l m') (here && !value) now := by
          refine ⟨fun h => ?_, hmiss.mono le4, (hp.mono le).row⟩
          obtain ⟨h, no⟩ := Bool.and_eq_true_iff.1 h
          rw [kept (by simpa [h] using no)]
          exact hp.run h
        have ⟨sound5, open5⟩ := leave_holds (order := order) (follows m') sound4 missed
        have there : Place.Holds { p with index := p.index + 1, guard := (s1.both p.guard hit).1 } vs4
            (Course.leg code (memory.map (·.region start.regs)) from' l m') (here && value) ⟨now.regs, m'⟩ := by
          refine ⟨fun h => ⟨rfl, fun e => absurd e (by simp only; omega), fun _ => ?_⟩, hthere.mono (le3.trans le4),
            holds_rows (fun i => (regs i).mono le) (fun _ _ _ h => by simp [Course.leg] at h)⟩
          have ⟨h', on⟩ := Bool.and_eq_true_iff.1 h
          have at' := hp.run h'
          have step : RV32.step code (memory.map (·.region start.regs)) p.index now =
              some (.at (p.index + 1) ⟨now.regs, m'⟩) := by
            simp only [RV32.step, hd]
            rw [ite_eq_left_of_eq_true _ _ (eq_true (ok on)), at'.1]
            simp only [m', h, ite_true]
          exact reaches_snoc (at'.2.2 (by omega)) step
        obtain ⟨vs5, le5, sound6, open6⟩ := arrive_holds (order := order) sound5 rfl there
        refine ⟨vs5, m', le.trans le5, sound6, fun h => open6 ?_,
          fun y hy => (earlier.1 y hy).mono (le.trans le5), m, _, _, _, earlier.2.mono (le.trans le5),
          ha.mono (le2.trans (le3.trans (le4.trans le5))), (regs rs2).mono (le.trans le5),
          hthere.mono (le3.trans (le4.trans le5)), rfl⟩
        cases both : here && value with
        | true => exact .inl rfl
        | false =>
          refine .inr (open5 ?_)
          obtain ⟨q, hq, now', isOpen⟩ := h
          rw [hs] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · cases hp.guard.unique isOpen.guard
            exact .inl (by simpa using both)
          · exact .inr (open4 both ⟨q, hq, now', isOpen.mono (le1.trans (le2.trans le3))⟩)
    · obtain ⟨s1, hs1, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      obtain ⟨vs1, le1, sound1, open1⟩ := Paths.step_holds (follows m) sound ⟨began, empty⟩ hs1
      exact ⟨vs1, m, le1, sound1, open1, earlier.mono le1⟩

theorem Paths.legFollow_fits {order : Option Order} {limit : Nat}
    (fits : s.Fits vs (Course.leg code (memory.map (·.region start.regs)) from' l m))
    (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i)) (earlier : seen.Holds vs first m)
    (h : Paths.legFollow code (lines code) memory order limit seen s = some (s', seen')) :
    ∃ vs' m', vs <+: vs' ∧ s'.Fits vs' (Course.leg code (memory.map (·.region start.regs)) from' l m') ∧
      seen'.Holds vs' first m' := by
  induction limit generalizing s vs seen m with
  | zero =>
    cases h
    exact ⟨vs, m, List.prefix_rfl, fits, earlier⟩
  | succ limit ih =>
    unfold Paths.legFollow at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨vs, m, List.prefix_rfl, fits, earlier⟩
      · split at h
        · cases h
        · rename_i s1 seen1 hs
          rw [Paths.ready_eq] at h
          obtain ⟨vs1, m1, le1, sound, one, earlier1⟩ := Paths.legStep_holds fits.sound began earlier hs
          obtain ⟨vs2, m2, le2, fits', earlier2⟩ :=
            ih ⟨sound, one fits.one⟩ (fun i => (began i).mono le1) earlier1 h
          exact ⟨vs2, m2, le1.trans le2, fits', earlier2⟩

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
others, and the loads and stores so far.
-/
def Paths.leg (code : List Encoded) (memory : List Part) (head from' stop turn limit : Nat) (row : Rows)
    (seen : Seen) (s : Paths) : Option (Place × List Place × Seen × Paths) :=
  if from' < code.length then
    match ({ s with places := [{ index := from', turn, guard := ⟨row 0, 0, false⟩, row }] } : Paths).legFollow code
        (lines code) memory (some (legOrder code head)) limit seen with
    | none => none
    | some (s, seen) => (s.landed stop).map fun (p, others) => (p, others, seen, s)
  else none

theorem Paths.leg_holds {code : List Encoded} {memory : List Part} {head from' stop turn limit : Nat} {row : Rows}
    {s s' : Paths} {vs : List Word} {course' : Course} {start l : RV32.State} {p : Place} {others : List Place}
    {seen seen' : Seen} {first : Mem}
    (sound : s.Sound vs course') (began : ∀ i : Reg, Puts vs i.toNat (read start.regs i))
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read l.regs i)) (earlier : seen.Holds vs first l.mem)
    (h : s.leg code memory head from' stop turn limit row seen = some (p, others, seen', s')) :
    ∃ vs' now m, from' < code.length ∧ vs <+: vs' ∧
      s'.Sound vs' (Course.leg code (memory.map (·.region start.regs)) from' l m) ∧
      (∀ i : Reg, Puts vs' (p.row i.toNat) (read now.regs i)) ∧
      ((Course.leg code (memory.map (·.region start.regs)) from' l m).Here stop now ∨
        ∃ q ∈ others, Settles vs' q.guard true) ∧ seen'.Holds vs' first m := by
  unfold Paths.leg at h
  split at h
  · rename_i inside
    split at h
    · cases h
    · rename_i s1 seen1 hs
      obtain ⟨⟨p', others'⟩, hl, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      have here : Place.Holds { index := from', turn, guard := ⟨row 0, 0, false⟩, row } vs
          (Course.leg code (memory.map (·.region start.regs)) from' l l.mem) true l := by
        refine ⟨fun _ => ⟨rfl, fun h => absurd inside (by simp only at h; omega), fun _ => .refl⟩,
          ⟨Nat.zero_lt_succ _, fun rows hr => ?_⟩, holds_rows regs (fun _ _ _ h => by simp [Course.leg] at h)⟩
        have z : rows (row 0) = 0#32 := by simpa [read_zero] using regs 0#5 rows hr
        simp [Lit.eval, z]
      have fits : Paths.Fits { s with places := [{ index := from', turn, guard := ⟨row 0, 0, false⟩, row }] } vs
          (Course.leg code (memory.map (·.region start.regs)) from' l l.mem) :=
        ⟨⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
          fun q hq => by cases List.mem_singleton.1 hq; exact ⟨true, l, here⟩⟩, ⟨_, .head _, l, here⟩⟩
      obtain ⟨vs1, m, le1, fits1, earlier1⟩ := Paths.legFollow_fits fits began earlier hs
      obtain ⟨now, prow, there⟩ := Paths.landed_fits hl fits1
      refine ⟨vs1, now, m, inside, le1, fits1.sound, fun i => ?_, there, earlier1⟩
      exact held_reg [] now i ▸ prow i.toNat (by simp [Course.leg, i.isLt])
  · cases h

/--
Goes `rounds` times round the loop from its start, with the registers in the rows `row`. The result is the rows at
the start of the loop after that, the places where a run would be that did not come back each time, and the loads and
stores.
-/
def Paths.legs (code : List Encoded) (memory : List Part) (head limit : Nat) :
    Nat → Rows → Seen → Paths → Option (Rows × List Place × Seen × Paths)
  | 0, row, seen, s => some (row, [], seen, s)
  | rounds + 1, row, seen, s =>
    match s.leg code memory head head head 0 limit row seen with
    | none => none
    | some (p, others, seen, s) =>
      match Paths.legs code memory head limit rounds p.row seen s with
      | none => none
      | some (row, more, seen, s) => some (row, others ++ more, seen, s)

theorem Paths.legs_holds {code : List Encoded} {memory : List Part} {head limit rounds : Nat} {start : RV32.State}
    {first : Mem} :
    ∀ {row row' : Rows} {s s' : Paths} {vs : List Word} {course : Course} {l : RV32.State} {others : List Place}
      {seen seen' : Seen}, s.Sound vs course → (∀ i : Reg, Puts vs i.toNat (read start.regs i)) →
      (∀ i : Reg, Puts vs (row i.toNat) (read l.regs i)) → seen.Holds vs first l.mem →
      Paths.legs code memory head limit rounds row seen s = some (row', others, seen', s') →
      ∃ vs' now course' m, vs <+: vs' ∧ s'.Sound vs' course' ∧ (∀ i : Reg, Puts vs' (row' i.toNat) (read now.regs i)) ∧
        ((now.mem = m ∧ Reaches code (memory.map (·.region start.regs)) head l head now) ∨
          ∃ q ∈ others, Settles vs' q.guard true) ∧ seen'.Holds vs' first m := by
  induction rounds with
  | zero =>
    intro row row' s s' vs course l others seen seen' sound _ regs earlier h
    cases h
    exact ⟨vs, l, course, l.mem, List.prefix_rfl, sound, regs, .inl ⟨rfl, .refl⟩, earlier⟩
  | succ rounds ih =>
    intro row row' s s' vs course l others seen seen' sound began regs earlier h
    simp only [Paths.legs] at h
    split at h
    · cases h
    rename_i p first' seen1 s1 hleg
    split at h
    · cases h
    rename_i more _ _ hlegs
    cases h
    obtain ⟨vs1, now1, m1, inside, le1, sound1, prow, there1, earlier1⟩ :=
      Paths.leg_holds sound began regs earlier hleg
    -- a run that did not come back goes on from the same registers here, with the memory that the stores give
    obtain ⟨vs2, now2, course2, m2, le2, sound2, rows, there2, earlier2⟩ := ih (l := ⟨now1.regs, m1⟩) sound1
      (fun i => (began i).mono le1) prow earlier1 hlegs
    refine ⟨vs2, now2, course2, m2, le1.trans le2, sound2, rows, ?_, earlier2⟩
    rcases there1 with here | ⟨q, hq, settles⟩
    · rcases there2 with ⟨mem, reaches⟩ | ⟨q, hq, settles⟩
      · have same : (⟨now1.regs, m1⟩ : RV32.State) = now1 := by rw [← here.1]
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

/--
Paths with no place yet, and all that the conditions say about the registers at the start and the parts of memory. If
there are no rows for what they say about the parts, that is left out.
-/
def Paths.opening (assume : List Cond) : Paths :=
  let t := Sat.start 32 assume
  let s := Paths.ofState t
  (s.allApart t.row assume).getD s

/-- The rows at the start of the code, for an input that meets the conditions. -/
theorem start_regs {assume : List Cond} {s : RV32.State} (hr : ∀ cond ∈ assume, cond.Holds s.regs) :
    ∃ first, (Paths.opening assume).Sound first ⟨[], fun _ _ => True⟩ ∧
      (∀ i : Reg, Puts first ((start 32 assume).row i.toNat) (read s.regs i)) ∧
      ∀ i : Reg, Puts first i.toNat (read s.regs i) := by
  obtain ⟨first, next, places, began⟩ := start_rows (width := 32) (bytes := []) (given := [])
    (holds := fun i => read s.regs (.ofNat 5 i)) hr (Nat.le_refl _) (fun i => by simp) (by simp) (by simp)
  have own (i : Reg) : Puts first i.toNat (read s.regs i) := by simpa using places i.toNat i.isLt
  have regs (i : Reg) : Puts first ((start 32 assume).row i.toNat) (read s.regs i) := by
    rw [start_row i.isLt]
    exact own i
  have sound := Paths.ofState_sound (course := ⟨[], fun _ _ => True⟩) next began
  simp only [Paths.opening]
  cases h : (Paths.ofState (start 32 assume)).allApart (start 32 assume).row assume with
  | none => exact ⟨first, sound, regs, own⟩
  | some s' =>
    obtain ⟨vs, le, sound'⟩ := Paths.allApart_holds sound regs hr h
    exact ⟨vs, sound', fun i => (regs i).mono le, fun i => (own i).mono le⟩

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
What contradicts itself if the pairs of rows of `checks` hold the same, those of memory too, and none of the literals
`others` is true.
-/
def checkProblem (st : Statement) (base a b : Nat → Nat) (zs : List Nat) (memory : Nat × Nat) (others : List Lit)
    (next : Nat) (families : List Family) (known : List Known) : Problem :=
  let pairs := memory :: checks st base a b zs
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

/-- What a contradiction means for the pairs of `checks`: the facts hold, and so do the frames. The pair of memory holds
the same. -/
theorem checks_hold {st : Statement} {base a b : Nat → Nat} {zs : List Nat} {others : List Lit} {next : Nat}
    {families : List Family} {known : List Known} {vs : List Word} {start l r : Regs} {now : Now}
    {memory : Nat × Nat} {v w : Word}
    (contradiction : ∀ rows,
      (∀ f ∈ (checkProblem st base a b zs memory others next families known).families, f.Holds rows) →
      (∀ k ∈ (checkProblem st base a b zs memory others next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (rowA : ∀ i < 32, Puts vs (a i) (read l (.ofNat 5 i))) (rowB : ∀ i < 32, Puts vs (b i) (read r (.ofNat 5 i)))
    (rowBase : ∀ i < 32, Puts vs (base i) (read start (.ofNat 5 i)))
    (rowZ : ∀ j < st.facts.length, Puts vs (zs.getD j 0) (factValue st start now j))
    (rowV : Puts vs memory.1 v) (rowW : Puts vs memory.2 w) :
    (∀ g ∈ others, ¬ Settles vs g true) ∧ v = w ∧ (∀ f ∈ st.facts, f.Holds start now l r = true) ∧
      (∀ x, x ∉ st.leftWritten → read l x = read start x) ∧
      (∀ x, x ∉ st.rightWritten → read r x = read start x) := by
  have zero : ∃ v, Puts vs (base 0) v := ⟨_, rowBase 0 (by decide)⟩
  obtain ⟨none, same⟩ := pairs_same (pairs := memory :: checks st base a b zs) contradiction hnext hfamilies hknown
    (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨⟨_, rowV⟩, ⟨_, rowW⟩⟩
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
  have memorySame := same _ (.head _) _ _ rowV rowW
  have same := fun x hx => same x (.tail _ hx)
  refine ⟨none, memorySame, fun f hf => ?_, fun x hx => ?_, fun x hx => ?_⟩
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
and the stores. -/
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
  /-- the loads of both sides, with what was in memory at the start -/
  reads : List Read
  /-- the stores of each side, the newest first -/
  leftWrites : List Write
  rightWrites : List Write
  s : Paths

/--
What contradicts itself if the statement holds at the end of the legs, with the numbers `k`, and no run is anywhere
else. Memory has to be the same on both sides, and as at the start of the code unless the statement says otherwise.
-/
def Legs.problem (st : Statement) (base : Rows) (k : Count → Nat) (legs : Legs) : Option Problem :=
  bif st.sameMemory || (legs.leftWrites.isEmpty && legs.rightWrites.isEmpty) then
    match legs.s.rowsBy (Paths.factRow st base k) (List.range st.facts.length) with
    | none => none
    | some (zs, s) =>
      (s.memories base legs.leftWrites legs.rightWrites).map fun (x, y, s) =>
        checkProblem st base legs.leftAfter legs.rightAfter zs (x, y) (legs.others.map (·.guard)) s.next s.families
          s.known
  else none

/-- What a contradiction means for the end of the legs. -/
theorem Legs.problem_holds {st : Statement} {base : Rows} {k : Count → Nat} {legs : Legs} {p : Problem}
    {vs : List Word} {course : Course} {start l r : Regs} {now : Now} {first m m' : Mem}
    (hp : legs.problem st base k = some p)
    (contradiction : ∀ rows, (∀ f ∈ p.families, f.Holds rows) → (∀ x ∈ p.known, x.Holds rows) → False)
    (sound : legs.s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read start i))
    (hk : ∀ c, Puts vs (k c) (now c)) (left : ∀ i : Reg, Puts vs (legs.leftAfter i.toNat) (read l i))
    (right : ∀ i : Reg, Puts vs (legs.rightAfter i.toNat) (read r i))
    (leftStored : Stored vs first legs.leftWrites m) (rightStored : Stored vs first legs.rightWrites m') :
    (∀ q ∈ legs.others, ¬ Settles vs q.guard true) ∧ m = m' ∧ (st.sameMemory = false → m = first) ∧
      (∀ f ∈ st.facts, f.Holds start now l r = true) ∧ (∀ x, x ∉ st.leftWritten → read l x = read start x) ∧
      ∀ x, x ∉ st.rightWritten → read r x = read start x := by
  unfold Legs.problem at hp
  cases covered : st.sameMemory || (legs.leftWrites.isEmpty && legs.rightWrites.isEmpty) with
  | false =>
    rw [covered] at hp
    cases hp
  | true =>
  rw [covered, Bool.cond_true] at hp
  split at hp
  · cases hp
  rename_i zs s1 hrows
  obtain ⟨vs1, le1, sound1, zrows⟩ := Paths.factRows_holds sound regs hk hrows
  obtain ⟨⟨x, y, s2⟩, h2, eq⟩ := Option.map_eq_some_iff.1 hp
  cases eq
  -- the contradiction is about one byte of memory, and that can be any
  have at' (b : Word) : (∀ q ∈ legs.others, ¬ Settles vs q.guard true) ∧ m b = m' b ∧
      (∀ f ∈ st.facts, f.Holds start now l r = true) ∧ (∀ x, x ∉ st.leftWritten → read l x = read start x) ∧
      ∀ x, x ∉ st.rightWritten → read r x = read start x := by
    obtain ⟨vs2, v, w, le2, sound2, -, hv, hw, byte⟩ := Paths.memories_holds sound1 (fun i => (regs i).mono le1)
      (leftStored.mono le1) (rightStored.mono le1) h2 b
    have le := le1.trans le2
    obtain ⟨none, same, rest⟩ := checks_hold (l := l) (r := r) contradiction sound2.next sound2.families sound2.known
      (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (left (.ofNat 5 i)).mono le)
      (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (right (.ofNat 5 i)).mono le)
      (fun i hi => by simpa [Nat.mod_eq_of_lt hi] using (regs (.ofNat 5 i)).mono le)
      (fun j hj => (zrows j hj).mono le2) hv hw
    exact ⟨fun q hq settles => none _ (List.mem_map_of_mem hq) (settles.mono le), byte same, rest⟩
  refine ⟨(at' 0#32).1, funext fun b => (at' b).2.1, fun no => ?_, (at' 0#32).2.2⟩
  rw [no, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at covered
  rw [covered.1] at leftStored
  exact leftStored

/--
Follows both sides for one step from where the statement holds. The rows start with the registers at the start of the
code, and a row for `k * 2 ^ shift`, which is below the number in the register `rounds`, and has zeros below bit
`shift`. The registers of both sides at the start of the step are in rows that the statement gives. Then each side
goes as many rounds as the statement says, each in at most `limit` steps. What the words of the sums are at the start
of the code says nothing about memory now if a step may change it.
-/
def roundLegs (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Legs :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.opening c.assume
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
            match Paths.legs c.left c.memory leftHead limit st.leftRounds (Rows.of lzs)
              { reads := bif st.sameMemory then [] else counts.reads } s with
            | none => none
            | some (left, lefts, seenL, s) =>
              match Paths.legs c.right c.memory rightHead limit st.rightRounds (Rows.of rzs) seenL.again s with
              | none => none
              | some (right, rights, seenR, s) =>
                some ⟨counts.now, counts.after, .of lzs, .of rzs, left, right, lefts ++ rights, seenR.reads,
                  seenL.writes, seenR.writes, s⟩

/-- What contradicts itself if the statement holds again after one step from the start of both loops. -/
def roundProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let base := (start 32 c.assume).row
  match roundLegs c st leftHead rightHead limit with
  | none => none
  | some legs => legs.problem st base legs.after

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
  obtain ⟨k, hk, equal, lmem, facts, lframe, rframe⟩ := holds
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  obtain ⟨first, sound0, regs, own⟩ := start_regs hr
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
  have sound3 := Paths.multiple_holds (z := (Paths.opening c.assume).fresh.1) (n := 2 ^ st.shift)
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
  rename_i leftAfter lefts seenL s6 hlleg
  have words : Seen.Holds vs5 l.mem l.mem { reads := bif st.sameMemory then [] else counts.reads } := by
    refine ⟨fun x hx => ?_, rfl⟩
    cases same : st.sameMemory with
    | true =>
      rw [same] at hx
      exact absurd hx List.not_mem_nil
    | false =>
      rw [same] at hx
      rw [lmem same]
      exact (words x hx).mono (le4.trans le5)
  obtain ⟨vs6, nowL, _, m1, le6, sound6, prow, thereL, seen1⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    sound5 (fun i => (own i).mono up3) (fun i => (lrows i).mono le5) words hlleg
  have up4 := up3.trans le6
  split at hlegs
  · cases hlegs
  rename_i rightAfter rights _ s7 hrleg
  obtain ⟨vs7, nowR, _, m2, le7, sound7, qrow, thereR, seen2⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    (l := r) (first := l.mem) sound6 (fun i => (own i).mono up4) (fun i => (rrows i).mono le6)
    (by rw [← equal]; exact seen1.again) hrleg
  have up5 := up4.trans le7
  cases hlegs
  -- what the contradiction says
  obtain ⟨none, equal', same, facts', lframe', rframe'⟩ := Legs.problem_holds (l := nowL.regs) (r := nowR.regs) hp
    contradiction sound7 (fun i => (regs i).mono up5) (fun c => (after c).mono (le4.trans (le5.trans (le6.trans le7))))
    (fun i => (prow i).mono le7) qrow (seen1.2.mono le7) seen2.2
  have backL : nowL.mem = m1 ∧ Reaches c.left (c.parts s.regs) leftHead l leftHead nowL := by
    rcases thereL with back | ⟨g, hg, settles⟩
    · exact back
    · exact absurd (settles.mono le7) (none _ (List.mem_append_left _ hg))
  have backR : nowR.mem = m2 ∧ Reaches c.right (c.parts s.regs) rightHead r rightHead nowR := by
    rcases thereR with back | ⟨g, hg, settles⟩
    · exact back
    · exact absurd settles (none _ (List.mem_append_right _ hg))
  refine ⟨nowL, nowR, backL.2, backR.2, k + 1#32, ?_, by rw [backL.1, backR.1, equal'],
    fun no => by rw [backL.1, same no, lmem no], facts', lframe', rframe'⟩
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
  let s := Paths.opening c.assume
  match s.leg c.left c.memory leftHead 0 leftHead (if leftHead = 0 then c.left.length + 2 else 0) limit base {} with
  | none => none
  | some (p, lefts, seenL, s) =>
    match s.leg c.right c.memory rightHead 0 rightHead (if rightHead = 0 then c.right.length + 2 else 0) limit
      base seenL.again with
    | none => none
    | some (q, rights, seenR, s) =>
      some ⟨fun _ => base 0, fun _ => base 0, base, base, p.row, q.row, lefts ++ rights, seenR.reads, seenL.writes,
        seenR.writes, s⟩

/--
What contradicts itself if the statement holds when both sides first get to the start of their loops, with no
step done.
-/
def startProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let base := (start 32 c.assume).row
  if leftHead < c.left.length ∧ rightHead < c.right.length then
    match startLegs c leftHead rightHead limit with
    | none => none
    | some legs => legs.problem st base legs.now
  else none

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
  rename_i p lefts seenL s1 hlleg
  obtain ⟨vs1, nowL, m1, insideL, le1, sound1, prow, thereL, seen1⟩ := Paths.leg_holds (memory := c.memory)
    (start := s) (first := s.mem) sound0 own regs (.start fun _ h => absurd h List.not_mem_nil) hlleg
  split at hlegs
  · cases hlegs
  rename_i q rights _ s2 hrleg
  cases hlegs
  simp only at hp
  obtain ⟨vs2, nowR, m2, insideR, le2, sound2, qrow, thereR, seen2⟩ := Paths.leg_holds (memory := c.memory)
    (start := s) sound1 (fun i => (own i).mono le1) (fun i => (regs i).mono le1) seen1.again hrleg
  have up2 := le1.trans le2
  obtain ⟨none, equal, same, facts, lframe, rframe⟩ := Legs.problem_holds (l := nowL.regs) (r := nowR.regs)
    (now := st.now s 0#32 _) hp contradiction sound2 (fun i => (regs i).mono up2)
    (fun c => by simpa [read_zero, st.now_zero s _ c] using (regs 0#5).mono up2) (fun i => (prow i).mono le2) qrow
    (seen1.2.mono le2) seen2.2
  have hereL : (Course.leg c.left (c.parts s.regs) 0 s m1).Here leftHead nowL := by
    rcases thereL with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd (settles.mono le2) (none _ (List.mem_append_left _ hg))
  have hereR : (Course.leg c.right (c.parts s.regs) 0 s m2).Here rightHead nowR := by
    rcases thereR with here | ⟨g, hg, settles⟩
    · exact here
    · exact absurd settles (none _ (List.mem_append_right _ hg))
  exact ⟨nowL, nowR, hereL.2.2 heads.1, hereR.2.2 heads.2, 0#32, by simpa using (whole_holds steps hr).2,
    by rw [hereL.1, hereR.1, equal], fun no => by rw [hereL.1, same no], facts, lframe, rframe⟩

/-! ## After the loops -/

/--
What contradicts itself if both sides return with the same: the registers that count, in the rows `p` and `q`, and
memory behind the stores of each side.
-/
def agreeProblem (c : Claim) (base p q : Rows) (others : List Place) (left right : List Write) (s : Paths) :
    Option Problem :=
  (s.memories base left right).map fun (x, y, s) =>
    compare 33 (counts c []) (others.map (·.guard)) (fun i => bif Nat.blt i 32 then p i else x)
      (fun i => bif Nat.blt i 32 then q i else y) s.next s.families s.known

/--
What a contradiction means for two runs that come to the end of the code, if no run is anywhere else: both return, and
with the same.
-/
theorem agree_of_derived {c : Claim} {s l r nowL nowR : RV32.State} {fromL fromR : Nat} {base p q : Rows}
    {others : List Place} {left right : List Write} {after : Paths} {vs : List Word} {course : Course} {prob : Problem}
    {first m m' : Mem} (hp : agreeProblem c base p q others left right after = some prob)
    (contradiction : ∀ rows, (∀ f ∈ prob.families, f.Holds rows) → (∀ k ∈ prob.known, k.Holds rows) → False)
    (sound : after.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read s.regs i))
    (prow : ∀ i : Reg, Puts vs (p i.toNat) (read nowL.regs i))
    (qrow : ∀ i : Reg, Puts vs (q i.toNat) (read nowR.regs i))
    (thereL : (Course.leg c.left (c.parts s.regs) fromL l m).Here c.left.length nowL ∨
      ∃ x ∈ others, Settles vs x.guard true)
    (thereR : (Course.leg c.right (c.parts s.regs) fromR r m').Here c.right.length nowR ∨
      ∃ x ∈ others, Settles vs x.guard true) (leftStored : Stored vs first left m)
    (rightStored : Stored vs first right m') :
    ∃ a b, Returns c.left (c.parts s.regs) a fromL l ∧ Returns c.right (c.parts s.regs) b fromR r ∧
      c.Agree s.regs a b := by
  obtain ⟨⟨x, y, s1⟩, h1, eq⟩ := Option.map_eq_some_iff.1 hp
  cases eq
  -- the contradiction is about one byte of memory, and that can be any
  have at' (b : Word) : (∀ q ∈ others, ¬ Settles vs q.guard true) ∧ m b = m' b ∧
      ∀ i < 32, counts c [] i = true → read nowL.regs (.ofNat 5 i) = read nowR.regs (.ofNat 5 i) := by
    obtain ⟨vs1, v, w, le, sound1, -, hv, hw, byte⟩ :=
      Paths.memories_holds sound regs leftStored rightStored h1 b
    have row {rows : Rows} {now : Regs} {x : Nat} {v : Word} (hrows : ∀ i : Reg, Puts vs (rows i.toNat) (read now i))
        (hx : Puts vs1 x v) (i : Nat) (_ : i < 33) :
        Puts vs1 (bif Nat.blt i 32 then rows i else x) (if i < 32 then read now (.ofNat 5 i) else v) := by
      by_cases hi : i < 32
      · rw [show Nat.blt i 32 = true by simpa using hi, Bool.cond_true, ite_eq_left hi]
        simpa [Nat.mod_eq_of_lt hi] using (hrows (.ofNat 5 i)).mono le
      · rw [show Nat.blt i 32 = false by rw [← Bool.not_eq_true]; simpa using hi, Bool.cond_false, ite_eq_right hi]
        exact hx
    obtain ⟨returned, same⟩ := compare_same contradiction sound1.next sound1.families sound1.known (row prow hv)
      (row qrow hw)
    refine ⟨fun q hq settles => returned _ (List.mem_map_of_mem hq) (settles.mono le),
      byte (by simpa using same 32 (by decide) rfl), fun i hi h => ?_⟩
    simpa [hi] using same i (by omega) h
  have away {P : Prop} (h : ∃ x ∈ others, Settles vs x.guard true) : P :=
    let ⟨_, hx, settles⟩ := h
    absurd settles ((at' 0#32).1 _ hx)
  have hereL := thereL.elim id away
  have hereR := thereR.elim id away
  have equal (i : Reg) (hi : i = 1#5 ∨ i ∉ c.mayDiffer) : read nowL.regs i = read nowR.regs i := by
    have := (at' 0#32).2.2 i.toNat i.isLt (by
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
    rw [hereL.1, hereR.1]
    exact (at' address).2.1

/--
What contradicts itself if both sides return with the same from the start of their loops, with all steps done
and the statement holding there.
-/
def finishProblem (c : Claim) (st : Statement) (leftHead rightHead limit : Nat) : Option Problem :=
  let t := start 32 c.assume
  let base := t.row
  let s := Paths.opening c.assume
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
        match s.leg c.left c.memory leftHead leftHead c.left.length 0 limit (Rows.of lzs) {} with
        | none => none
        | some (p, lefts, seenL, s) =>
          match s.leg c.right c.memory rightHead rightHead c.right.length 0 limit (Rows.of rzs) seenL.again
            with
          | none => none
          | some (q, rights, seenR, s) =>
            agreeProblem c base p.row q.row (lefts ++ rights) seenL.writes seenR.writes s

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
  obtain ⟨k, hk, equal, -, facts, lframe, rframe⟩ := holds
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
  rename_i p lefts seenL s3 hlleg
  obtain ⟨vs3, nowL, m1, -, le3, sound3, prow, thereL, seen1⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    (first := l.mem) sound2 (fun i => (own i).mono up2) (fun i => (lrows i).mono le2)
    (.start fun _ h => absurd h List.not_mem_nil) hlleg
  split at hp
  · cases hp
  rename_i q rights _ s4 hrleg
  obtain ⟨vs4, nowR, m2, -, le4, sound4, qrow, thereR, seen2⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    (l := r) (first := l.mem) sound3 (fun i => (own i).mono (up2.trans le3)) (fun i => (rrows i).mono le3)
    (by rw [← equal]; exact seen1.again) hrleg
  exact agree_of_derived hp contradiction sound4 (fun i => (regs i).mono (up2.trans (le3.trans le4)))
    (fun i => (prow i).mono le4) qrow
    (thereL.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_left _ hq, settles.mono le4⟩)
    (thereR.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_right _ hq, settles⟩) (seen1.2.mono le4) seen2.2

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
  let s := Paths.opening c.assume
  match s.calc base .sltu (base 0) (base st.rounds.toNat) with
  | none => none
  | some (some', s) =>
    match (s.knowing some' 1#32).counts st base (base 0) with
    | none => none
    | some (counts, s) =>
      let s := (s.knowing (counts.now .forward) 0#32).knowing (counts.now .backward) 0#32
      match s.leg c.left c.memory leftHead 0 leftHead (if leftHead = 0 then c.left.length + 2 else 0) limit base
        { reads := counts.reads } with
      | none => none
      | some (p, lefts, seenL, s) =>
        match Paths.legs c.left c.memory leftHead limit more.1 p.row seenL s with
        | none => none
        | some (left, lefts', seenL, s) =>
          match s.leg c.right c.memory rightHead 0 rightHead (if rightHead = 0 then c.right.length + 2 else 0) limit
            base seenL.again with
          | none => none
          | some (q, rights, seenR, s) =>
            match Paths.legs c.right c.memory rightHead limit more.2 q.row seenR s with
            | none => none
            | some (right, rights', seenR, s) =>
              some ⟨counts.now, counts.after, base, base, left, right, (lefts ++ lefts') ++ (rights ++ rights'),
                seenR.reads, seenL.writes, seenR.writes, s⟩

/-- What contradicts itself if the statement holds when both sides have done one step, for inputs that ask for one. -/
def enterProblem (c : Claim) (st : Statement) (more : Nat × Nat) (leftHead rightHead limit : Nat) : Option Problem :=
  let base := (start 32 c.assume).row
  if leftHead < c.left.length ∧ rightHead < c.right.length then
    match enterLegs c st more leftHead rightHead limit with
    | none => none
    | some legs => legs.problem st base legs.after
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
  rename_i p lefts seenL s2 hlleg
  obtain ⟨vs2, nowL, m1, insideL, le2, sound2, prow, thereL, seen1⟩ := Paths.leg_holds (memory := c.memory)
    (start := s) (first := s.mem) soundc (fun i => (own i).mono up1) (fun i => (regs i).mono up1) (.start words) hlleg
  split at hlegs
  · cases hlegs
  rename_i left lefts' seenL' s3 hllegs
  -- a run that is not there goes on from the same registers here, with the memory that the stores give
  obtain ⟨vs3, endL, _, m2, le3, sound3, lrow, thereL', seen2⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    (l := ⟨nowL.regs, m1⟩) sound2 (fun i => (own i).mono (up1.trans le2)) prow seen1 hllegs
  have up3 := up1.trans (le2.trans le3)
  split at hlegs
  · cases hlegs
  rename_i q rights _ s4 hrleg
  obtain ⟨vs4, nowR, m3, insideR, le4, sound4, qrow, thereR, seen3⟩ := Paths.leg_holds (memory := c.memory)
    (start := s) sound3 (fun i => (own i).mono up3) (fun i => (regs i).mono up3) seen2.again hrleg
  split at hlegs
  · cases hlegs
  rename_i right rights' _ s5 hrlegs
  obtain ⟨vs5, endR, _, m4, le5, sound5, rrow, thereR', seen4⟩ := Paths.legs_holds (memory := c.memory) (start := s)
    (l := ⟨nowR.regs, m3⟩) sound4 (fun i => (own i).mono (up3.trans le4)) qrow seen3 hrlegs
  have up5 := up3.trans (le4.trans le5)
  cases hlegs
  obtain ⟨none, equal, same, facts, lframe, rframe⟩ := Legs.problem_holds (l := endL.regs) (r := endR.regs) hp
    contradiction sound5 (fun i => (regs i).mono up5) (fun c => (after c).mono (le2.trans (le3.trans (le4.trans le5))))
    (fun i => (lrow i).mono (le4.trans le5)) rrow (seen2.2.mono (le4.trans le5)) seen4.2
  have away {q : Place} {vs : List Word} (settles : Settles vs q.guard true) (le : vs <+: vs5)
      (mem : q ∈ (lefts ++ lefts') ++ (rights ++ rights')) : False :=
    none _ mem (settles.mono le)
  have toL : endL.mem = m2 ∧ Reaches c.left (c.parts s.regs) 0 s leftHead endL := by
    rcases thereL with here | ⟨q, hq, settles⟩
    · rcases thereL' with ⟨mem, reaches⟩ | ⟨q, hq, settles⟩
      · have same : (⟨nowL.regs, m1⟩ : RV32.State) = nowL := by rw [← here.1]
        exact ⟨mem, (here.2.2 heads.1).trans (same ▸ reaches)⟩
      · exact (away settles (le4.trans le5) (by simp [hq])).elim
    · exact (away settles (le3.trans (le4.trans le5)) (by simp [hq])).elim
  have toR : endR.mem = m4 ∧ Reaches c.right (c.parts s.regs) 0 s rightHead endR := by
    rcases thereR with here | ⟨q, hq, settles⟩
    · rcases thereR' with ⟨mem, reaches⟩ | ⟨q, hq, settles⟩
      · have same : (⟨nowR.regs, m3⟩ : RV32.State) = nowR := by rw [← here.1]
        exact ⟨mem, (here.2.2 heads.2).trans (same ▸ reaches)⟩
      · exact (away settles List.prefix_rfl (by simp [hq])).elim
    · exact (away settles le5 (by simp [hq])).elim
  refine ⟨endL, endR, toL.2, toR.2, 0#32 + 1#32, ?_, by rw [toL.1, toR.1, equal], fun no => by rw [toL.1, same no],
    facts, lframe, rframe⟩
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
  let s := (Paths.opening c.assume).knowing (base st.rounds.toNat) 0#32
  match s.leg c.left c.memory leftBack 0 c.left.length (if leftBack = 0 then c.left.length + 2 else 0) limit base {}
    with
  | none => none
  | some (p, lefts, seenL, s) =>
    match s.leg c.right c.memory rightBack 0 c.right.length (if rightBack = 0 then c.right.length + 2 else 0) limit base
      seenL.again with
    | none => none
    | some (q, rights, seenR, s) =>
      agreeProblem c base p.row q.row (lefts ++ rights) seenL.writes seenR.writes s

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
  rename_i p lefts seenL s1 hlleg
  obtain ⟨vs1, nowL, m1, -, le1, sound1, prow, thereL, seen1⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    (first := s.mem) sound0 own regs (.start fun _ h => absurd h List.not_mem_nil) hlleg
  split at hp
  · cases hp
  rename_i q rights _ s2 hrleg
  obtain ⟨vs2, nowR, m2, -, le2, sound2, qrow, thereR, seen2⟩ := Paths.leg_holds (memory := c.memory) (start := s)
    sound1 (fun i => (own i).mono le1) (fun i => (regs i).mono le1) seen1.again hrleg
  exact agree_of_derived hp contradiction sound2 (fun i => (regs i).mono (le1.trans le2)) (fun i => (prow i).mono le2)
    qrow (thereL.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_left _ hq, settles.mono le2⟩)
    (thereR.imp id fun ⟨q, hq, settles⟩ => ⟨q, List.mem_append_right _ hq, settles⟩) (seen1.2.mono le2) seen2.2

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
