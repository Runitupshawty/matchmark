/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Place

/-!
# Following code along all its ways

`Paths.follow` goes through one piece of code, with its branches and jumps, and collects the clauses
about every number on the way. It keeps a list of open places and always goes on at the one with the
smallest index. So the two ways of an `if` meet before the code behind them is looked at, and a loop is
unrolled round by round.

What comes behind a loop has to wait until no run can be in the loop any more. Where the number of rounds
depends on the input, that is a question for the solver. So `Paths.along` can give a place up after a number
of rounds. Its guard stays on the list, and whoever uses the result has to show that it is never true.

`Paths.along_fits` says: for every input there are numbers for the new rows with which all clauses are
true, and the run is at one of the places on the list.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The instructions of the code, each by its index. -/
def lines (code : List Encoded) : Index (Encoded × Nat) := .ofList 8 code

/-- What `step` needs to do an instruction, with the registers in these rows. -/
def Paths.state (s : Paths) (row : Rows) : State where
  row := row
  next := s.next
  families := s.families
  known := s.known
  results := s.results
  constants := s.constants
  sums := s.sums

/-- The same places and facts, with the rows, clauses and results of `t`. -/
def Paths.having (s : Paths) (t : State) : Paths where
  places := s.places
  next := t.next
  families := t.families
  known := t.known
  results := t.results
  constants := t.constants
  sums := t.sums
  facts := s.facts

/--
Puts a place into a list that is in the order of the indices. If there is one with the same index, it
goes away.
-/
def put (p : Place) : List Place → List Place
  | [] => [p]
  | q :: rest =>
    if p.index < q.index then p :: q :: rest
    else if p.index = q.index then p :: rest
    else q :: put p rest

/-- The open place with the same index as `p`. -/
def Paths.meeting (s : Paths) (p : Place) : Option Place :=
  s.places.find? fun q => q.index == p.index

/-- One more place is open. If there is one with the same index, the two become one. -/
def Paths.arrive (s : Paths) (p : Place) : Paths :=
  match s.meeting p with
  | none => { s with places := put p s.places }
  | some q =>
    let (c, guard, s) := s.either q.guard p.guard
    let (rows, s) := s.chooseAll c q.row p.row (List.range 32)
    { s with places := put { index := p.index, guard, row := .of rows } s.places }

/-- Whether the branch is taken, if that is the same in every run. -/
def Paths.decided (s : Paths) (p : Place) (c : Branch) (a b : Reg) : Option Bool :=
  let t := s.state p.row
  if p.row a.toNat = p.row b.toNat then some (c.eval 0#32 0#32) else
  match t.number (p.row a.toNat), t.number (p.row b.toNat) with
  | some v, some w => some (c.eval v w)
  | _, _ => (Offset.difference s.sums (p.row a.toNat) (p.row b.toNat)).bind (Offset.decides · c)

/-- A literal that says whether the branch is taken, and the state with the rows that it needs. -/
def Paths.condition (s : Paths) (p : Place) (c : Branch) (a b : Reg) : Option (Lit × Paths) :=
  let x := p.row a.toNat
  let y := p.row b.toNat
  -- a comparison whose result goes to `x0`
  let below (op : Op) (value : Bool) :=
    match step (s.state p.row) (.reg op 0#5 a b) with
    | none => none
    | some t => (t.calculated op x y).map fun z => (⟨z, 0, value⟩, s.having t)
  match c with
  | .eq => some (s.equal x y)
  | .ne =>
    let (same, s) := s.equal x y
    some (same.flip, s)
  | .lt => below .slt true
  | .ge => below .slt false
  | .ltu => below .sltu true
  | .geu => below .sltu false

/-- From place `p` the run goes on at `taken` if `c` is true, and at `next` if it is false. -/
def Paths.fork (s : Paths) (p : Place) (c : Lit) (taken next : Nat) : Paths :=
  let (no, s) := s.both p.guard c.flip
  let (yes, s) := s.both p.guard c
  (s.arrive { p with index := next, guard := no }).arrive { p with index := taken, guard := yes }

/--
Does one instruction, at the first of the open places. A `ret` leads to a place behind the last
instruction. `none` means that the model does not cover the instruction, or that it leads out of the code.
`at'` are the `lines` of the code.
-/
def Paths.step (code : List Encoded) (at' : Index (Encoded × Nat)) (s : Paths) : Option Paths :=
  match s.places with
  | [] => none
  | p :: rest =>
    let s := { s with places := rest }
    match (at'.find p.index).bind Encoded.decode with
    | none => none
    | some .ret => some (s.arrive { p with index := code.length })
    | some (.jump offset) =>
      (target code p.index offset).map fun index => s.arrive { p with index }
    | some (.branch c a b offset) =>
      match target code p.index offset with
      | none => none
      | some index =>
        if p.index + 1 < code.length then
          match s.decided p c a b with
          | some taken => some (s.arrive { p with index := if taken then index else p.index + 1 })
          | none => (s.condition p c a b).map fun (taken, s) => s.fork p taken index (p.index + 1)
        else none
    | some i =>
      if p.index + 1 < code.length then
        (Sat.step (s.state p.row) i).map fun t =>
          (s.having t).arrive { p with index := p.index + 1, row := t.row }
      else none

/-- `go s`, with the tables worked out first. A table can stay the same for many steps, and each step reads it. -/
def Paths.ready {α : Type} (s : Paths) (go : Paths → α) : α :=
  s.results.ready fun results =>
  s.constants.ready fun constants =>
  s.sums.ready fun sums =>
  s.facts.ready fun facts => go { s with results, constants, sums, facts }

theorem Paths.ready_eq {α : Type} (s : Paths) (go : Paths → α) : s.ready go = go s := by
  simp only [Paths.ready, Index.ready_eq]

/-- Goes on until nothing but the place behind the last instruction is open, for at most `limit` steps. -/
def Paths.follow (code : List Encoded) (at' : Index (Encoded × Nat)) : Nat → Paths → Option Paths
  | 0, s => some s
  | limit + 1, s =>
    match s.places with
    | [] => none
    | p :: _ =>
      if p.index = code.length then some s
      else
        match s.step code at' with
        | none => none
        | some s => s.ready (follow code at' limit)

/--
Gives up the first of the open places, if it is in the code. It moves to an index that no run gets to, behind
all others. So nothing happens to it any more, and its guard is still on the list.
-/
def Paths.giveUp (code : List Encoded) (s : Paths) : Paths :=
  match s.places with
  | [] => s
  | p :: rest =>
    if p.index < code.length then
      { s with places := rest ++ [{ p with index := code.length + 1 }] }
    else s

/--
Follows the code by a plan. Each number says how many steps to take until the first open place is given up. At
the end nothing is left to give up, so code that only goes forward needs a single number.
-/
def Paths.along (code : List Encoded) (at' : Index (Encoded × Nat)) : List Nat → Paths → Option Paths
  | [], s => some s
  | limit :: plan, s =>
    match s.follow code at' limit with
    | none => none
    | some s => along code at' plan (s.giveUp code)

/--
The start: one place, at the first instruction, with the registers in the rows of `t`. Its guard is always
true, because `x0` is zero. The `facts` are about rows that are there already.
-/
def Paths.start (code : List Encoded) (t : State) (facts : Index Fact) : Option Paths :=
  if code.isEmpty then none else some {
    places := [{ index := 0, guard := ⟨t.row 0, 0, false⟩, row := t.row }]
    next := t.next
    families := t.families
    known := t.known
    results := t.results
    constants := t.constants
    sums := t.sums
    facts }

/-! ## What is true for one input -/

/--
The run of the code from the state `start` gets to instruction `index` with the registers `r`: what it ends
with from there, it ends with from the start. Behind the last instruction it has returned. The code may use
these parts of memory, but no load or store is followed, so memory is as it was at the start.
-/
def Gets (code : List Encoded) (parts : List Region) (start : RV32.State) (index : Nat) (r : Regs) : Prop :=
  if index = code.length then Returns code parts ⟨read r 1#5 &&& 0xfffffffe#32, r, start.mem⟩ 0 start
  else ∀ e, Returns code parts e index ⟨r, start.mem⟩ → Returns code parts e 0 start

/-- One step further. -/
theorem Gets.at {code : List Encoded} {parts : List Region} {start : RV32.State} {r r' : Regs}
    {index index' : Nat} (h : Gets code parts start index r) (hi : index < code.length)
    (hi' : index' < code.length)
    (hs : RV32.step code parts index ⟨r, start.mem⟩ = some (.at index' ⟨r', start.mem⟩)) :
    Gets code parts start index' r' := by
  unfold Gets at h ⊢
  rw [ite_eq_right (by omega)] at h ⊢
  exact fun e he => h e (.step hs he)

/-- A return leads behind the last instruction. -/
theorem Gets.exit {code : List Encoded} {parts : List Region} {start : RV32.State} {r : Regs} {index : Nat}
    (h : Gets code parts start index r) (hi : index < code.length)
    (hs : RV32.step code parts index ⟨r, start.mem⟩ =
      some (.exit ⟨read r 1#5 &&& 0xfffffffe#32, r, start.mem⟩)) :
    Gets code parts start code.length r := by
  unfold Gets at h ⊢
  rw [ite_eq_right (by omega)] at h
  rw [ite_eq_left rfl]
  exact h _ (.ret hs)

/-- Nothing happens behind the place where a run returns. -/
theorem Gets.nowhere {code : List Encoded} {parts : List Region} {start : RV32.State} {r : Regs} :
    Gets code parts start (code.length + 1) r := by
  unfold Gets
  rw [ite_eq_right (by omega)]
  intro e h
  cases h <;> rename_i hs <;> simp [RV32.step] at hs

/-! ### Putting a place into the list -/

theorem mem_put {p q : Place} {ps : List Place} (h : q ∈ put p ps) : q = p ∨ q ∈ ps := by
  induction ps with
  | nil => simpa [put] using h
  | cons a rest ih =>
    unfold put at h
    split at h
    · simpa using h
    · split at h
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact .inr (.tail _ h)
      · rcases List.mem_cons.1 h with h | h
        · exact .inr (h ▸ .head _)
        · exact (ih h).imp id (.tail _)

theorem mem_put_self (p : Place) (ps : List Place) : p ∈ put p ps := by
  induction ps with
  | nil => simp [put]
  | cons a rest ih =>
    unfold put
    split
    · exact .head _
    · split
      · exact .head _
      · exact .tail _ ih

/-- An old place is still there, or it is the one that had the same index. -/
theorem put_keeps {p q : Place} {ps : List Place} (h : q ∈ ps) :
    q ∈ put p ps ∨ ps.find? (fun a => a.index == p.index) = some q := by
  induction ps with
  | nil => cases h
  | cons a rest ih =>
    unfold put
    split
    · exact .inl (.tail _ h)
    · split
      · rename_i he
        rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp [he])
        · exact .inl (.tail _ h)
      · rename_i he
        rcases List.mem_cons.1 h with rfl | h
        · exact .inl (.head _)
        · refine (ih h).imp (.tail _) fun hf => ?_
          have : ¬ a.index = p.index := fun ha => he ha.symm
          simpa [List.find?_cons, this] using hf

/-! ### Every step keeps this true -/

variable {s : Paths} {p : Place} {vs : List Word} {Here : Nat → Regs → Prop} {here : Bool} {r : Regs}

theorem Paths.Sound.put (sound : s.Sound vs Here) (hp : p.Holds vs Here here r) :
    Paths.Sound { s with places := put p s.places } vs Here :=
  ⟨sound.next, sound.families, sound.known, sound.results, sound.constants, sound.sums, sound.facts,
    fun q hq => by
    rcases mem_put hq with rfl | hq
    · exact ⟨_, _, hp⟩
    · exact sound.places q hq⟩

/-- The run is still at one of the places after `put`, or it was at the one that went away. -/
theorem Paths.Open.put (h : s.Open vs Here) (p : Place) :
    Paths.Open { s with places := put p s.places } vs Here ∨
      ∃ q r, s.meeting p = some q ∧ q.Holds vs Here true r := by
  obtain ⟨q, hq, r, h⟩ := h
  exact (put_keeps hq).imp (fun hq => ⟨q, hq, r, h⟩) fun hq => ⟨q, r, hq, h⟩

theorem Paths.arrive_holds (sound : s.Sound vs Here) (hp : p.Holds vs Here here r) :
    ∃ vs', vs <+: vs' ∧ (s.arrive p).Sound vs' Here ∧
      (here = true ∨ s.Open vs Here → (s.arrive p).Open vs' Here) := by
  unfold Paths.arrive
  split
  · rename_i none
    refine ⟨vs, List.prefix_rfl, sound.put hp, ?_⟩
    rintro (rfl | h)
    · exact ⟨p, mem_put_self _ _, r, hp⟩
    · refine (h.put p).resolve_right ?_
      rintro ⟨q, _, hq, _⟩
      cases none.symm.trans hq
  · rename_i q meeting
    obtain ⟨there, r', hq⟩ := sound.places q (List.mem_of_find?_eq_some meeting)
    have same : q.index = p.index := by simpa using List.find?_some meeting
    have h := either_holds sound hq.guard hp.guard
    split
    rename_i c guard s1 he
    rw [he] at h
    obtain ⟨vs1, le1, sound1, places1, hg, chosen, hc, choice⟩ := h
    have small {i : Nat} (hi : i ∈ List.range 32) : (BitVec.ofNat 5 i).toNat = i := by
      simpa using Nat.mod_eq_of_lt (List.mem_range.1 hi)
    have h := chooseAll_holds (regs := List.range 32) (va := fun i => read r' (.ofNat 5 i))
      (vb := fun i => read r (.ofNat 5 i)) sound1 hc
      (fun i hi => by simpa only [small hi] using (hq.row (.ofNat 5 i)).mono le1)
      (fun i hi => by simpa only [small hi] using (hp.row (.ofNat 5 i)).mono le1)
    split
    rename_i rows s2 hrows
    rw [hrows] at h
    obtain ⟨vs2, le2, sound2, places2, hr⟩ := h
    have le := le1.trans le2
    have both : ({ index := p.index, guard, row := .of rows } : Place).Holds vs2 Here
        (there || here) (if chosen then r' else r) := by
      refine ⟨fun h => ?_, hg.mono le2, fun i => ?_⟩
      · have := choice h
        cases chosen with
        | true => exact same ▸ hq.run this
        | false => exact hp.run this
      · have := hr i.toNat i.toNat (by simp [i.isLt])
        rw [Rows.of_apply]
        cases chosen <;> simpa using this
    refine ⟨vs2, le, sound2.put both, ?_⟩
    rintro (rfl | h)
    · exact ⟨_, mem_put_self _ _, _, by simpa using both⟩
    · refine ((h.mono le (places2.trans places1)).put _).elim id ?_
      rintro ⟨a, r'', ha, h⟩
      -- the place that went away is `q`
      unfold Paths.meeting at ha meeting
      rw [show s2.places = s.places from places2.trans places1] at ha
      cases meeting.symm.trans ha
      cases (hq.guard.mono le).unique h.guard
      exact ⟨_, mem_put_self _ _, _, by simpa using both⟩

/-- What `step` needs to know at a place. -/
theorem Paths.Sound.state (sound : s.Sound vs Here) (hp : p.Holds vs Here here r)
    {rows : Nat → Word} (hr : Starts vs rows) : (s.state p.row).Fits rows r :=
  ⟨fun i => hp.row i rows hr, sound.families rows hr, sound.known rows hr, sound.results rows hr,
    sound.constants rows hr, sound.sums rows hr⟩

/-- An instruction that calculates puts its numbers in new rows, no matter whether the run gets there. -/
theorem Paths.having_holds {t : State} {i : Instr} (sound : s.Sound vs Here)
    (hp : p.Holds vs Here here r) (h : Sat.step (s.state p.row) i = some t) :
    (s.having t).Sound (vs ++ newRows r i) Here ∧
      ∀ rows, Starts (vs ++ newRows r i) rows → t.Fits rows (exec r i) := by
  have le : vs <+: vs ++ newRows r i := List.prefix_append ..
  have fits (rows : Nat → Word) (hr : Starts (vs ++ newRows r i) rows) :=
    step_fits h (sound.state hp (hr.of_prefix le)) fun j hj => by
      change rows (s.next + j) = _
      rw [sound.next]
      exact hr.behind hj
  refine ⟨⟨?_, fun rows hr => (fits rows hr).1.families, fun rows hr => (fits rows hr).1.known,
    fun rows hr => (fits rows hr).1.results, fun rows hr => (fits rows hr).1.constants,
    fun rows hr => (fits rows hr).1.sums,
    fun d hd => (sound.facts d hd).mono le, fun q hq => ?_⟩, fun rows hr => (fits rows hr).1⟩
  · have := (fits _ (starts_getD _)).2
    rw [List.length_append, ← sound.next]
    exact this
  · obtain ⟨b, r', h⟩ := sound.places q hq
    exact ⟨b, r', h.mono le⟩

theorem Paths.decided_holds {c : Branch} {a b : Reg} {taken : Bool} (sound : s.Sound vs Here)
    (hp : p.Holds vs Here here r) (h : s.decided p c a b = some taken) :
    taken = c.eval (read r a) (read r b) := by
  have fits := sound.state hp (starts_getD vs)
  unfold Paths.decided at h
  split at h
  · rename_i same
    cases h
    have eq : read r a = read r b := by
      rw [← fits.row a, ← fits.row b]
      change vs.getD (p.row a.toNat) 0#32 = vs.getD (p.row b.toNat) 0#32
      rw [same]
    rw [eq]
    cases c <;> simp [Branch.eval, BitVec.slt, BitVec.ult]
  · simp only at h
    split at h
    · rename_i v w hv hw
      cases h
      rw [(fits.number hv).symm.trans (fits.row a), (fits.number hw).symm.trans (fits.row b)]
    · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      have hd := Offset.difference_holds fits.sums hd
      exact Offset.decides_holds (fits.row a ▸ fits.row b ▸ hd ▸ h)

theorem Paths.condition_holds {s' : Paths} {c : Branch} {a b : Reg} {taken : Lit}
    (sound : s.Sound vs Here) (hp : p.Holds vs Here here r)
    (h : s.condition p c a b = some (taken, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' Here ∧ s'.places = s.places ∧
      Settles vs' taken (c.eval (read r a) (read r b)) := by
  have equal := equal_holds sound (hp.row a) (hp.row b)
  -- the four that look which number is smaller
  have below (op : Op) (value : Bool)
      (hc : ∀ v, v = op.eval (read r a) (read r b) →
        (v.getLsbD 0 == value) = c.eval (read r a) (read r b))
      (h : (match Sat.step (s.state p.row) (.reg op 0#5 a b) with
        | none => none
        | some t => (t.calculated op (p.row a.toNat) (p.row b.toNat)).map fun z =>
            ((⟨z, 0, value⟩ : Lit), s.having t)) = some (taken, s')) :
      ∃ vs', vs <+: vs' ∧ s'.Sound vs' Here ∧ s'.places = s.places ∧
        Settles vs' taken (c.eval (read r a) (read r b)) := by
    split at h
    · cases h
    · rename_i t ht
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨z, hz, h⟩ := h
      cases h
      have ⟨sound', fits⟩ := having_holds sound hp ht
      have le : vs <+: vs ++ newRows r (.reg op 0#5 a b) := List.prefix_append ..
      refine ⟨_, le, sound', rfl, by simp, fun rows hr => hc _ ?_⟩
      rw [(fits rows hr).calculated hz, (hp.row a).mono le rows hr, (hp.row b).mono le rows hr]
  unfold Paths.condition at h
  simp only at h
  cases c with
  | eq =>
    rw [Option.some.inj h] at equal
    exact equal
  | ne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨vs1, le1, sound1, places1, hs⟩ := equal
    exact ⟨vs1, le1, sound1, places1, hs.flip⟩
  | lt =>
    refine below .slt true ?_ h
    rintro _ rfl
    cases hb : (read r a).slt (read r b) <;> simp [Op.eval, Branch.eval, hb]
  | ge =>
    refine below .slt false ?_ h
    rintro _ rfl
    cases hb : (read r a).slt (read r b) <;> simp [Op.eval, Branch.eval, hb]
  | ltu =>
    refine below .sltu true ?_ h
    rintro _ rfl
    cases hb : (read r a).ult (read r b) <;> simp [Op.eval, Branch.eval, hb]
  | geu =>
    refine below .sltu false ?_ h
    rintro _ rfl
    cases hb : (read r a).ult (read r b) <;> simp [Op.eval, Branch.eval, hb]

/-- A branch: the run goes on at the one place or at the other. -/
theorem Paths.fork_holds {c : Lit} {taken next : Nat} {chosen : Bool} (sound : s.Sound vs Here)
    (hp : p.Holds vs Here here r) (hc : Settles vs c chosen)
    (go : here = true → Here (if chosen then taken else next) r) :
    ∃ vs', vs <+: vs' ∧ (s.fork p c taken next).Sound vs' Here ∧
      (here = true ∨ s.Open vs Here → (s.fork p c taken next).Open vs' Here) := by
  obtain ⟨vs1, le1, sound1, places1, hno⟩ := both_holds sound hp.guard hc.flip
  obtain ⟨vs2, le2, sound2, places2, hyes⟩ := both_holds sound1 (hp.guard.mono le1) (hc.mono le1)
  have no : Place.Holds { p with index := next, guard := (s.both p.guard c.flip).1 } vs2 Here
      (here && !chosen) r := by
    refine ⟨fun h => ?_, hno.mono le2, fun i => (hp.row i).mono (le1.trans le2)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simpa [h.2] using go h.1
  have yes : Place.Holds
      { p with index := taken, guard := ((s.both p.guard c.flip).2.both p.guard c).1 } vs2 Here
      (here && chosen) r := by
    refine ⟨fun h => ?_, hyes, fun i => (hp.row i).mono (le1.trans le2)⟩
    simp only [Bool.and_eq_true] at h
    simpa [h.2] using go h.1
  obtain ⟨vs3, le3, sound3, open3⟩ := arrive_holds sound2 no
  obtain ⟨vs4, le4, sound4, open4⟩ := arrive_holds sound3 (yes.mono le3)
  refine ⟨vs4, ((le1.trans le2).trans le3).trans le4, sound4, fun h => open4 ?_⟩
  rcases h with rfl | h
  · cases chosen with
    | true => exact .inl rfl
    | false => exact .inr (open3 (.inl rfl))
  · exact .inr (open3 (.inr (h.mono (le1.trans le2) (places2.trans places1))))

theorem startingAt_lt {code : List Encoded} {byte j : Nat} (h : startingAt code byte = some j) :
    j < code.length := by
  induction code generalizing byte j with
  | nil => simp [startingAt] at h
  | cons i rest ih =>
    unfold startingAt at h
    split at h
    · cases ‹_ :: _ = []›
    · cases h
      simp
    · rename_i heq _
      cases heq
      split at h
      · cases h
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ih hk
        simp only [List.length_cons]
        omega

theorem target_lt {code : List Encoded} {index j : Nat} {offset : Word}
    (h : target code index offset = some j) : j < code.length := by
  unfold target at h
  simp only at h
  split at h
  · exact startingAt_lt h
  · cases h

theorem Paths.step_holds {code : List Encoded} {parts : List Region} {start : RV32.State} {s' : Paths}
    (sound : s.Sound vs (Gets code parts start)) (h : s.step code (lines code) = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' (Gets code parts start) ∧
      (s.Open vs (Gets code parts start) → s'.Open vs' (Gets code parts start)) := by
  unfold Paths.step at h
  simp only [lines, Index.find_ofList] at h
  split at h
  · cases h
  · rename_i p rest hs
    obtain ⟨here, r, hp⟩ := sound.places p (hs ▸ .head _)
    let s0 : Paths := { s with places := rest }
    have sound0 : s0.Sound vs (Gets code parts start) :=
      ⟨sound.next, sound.families, sound.known, sound.results, sound.constants, sound.sums, sound.facts,
        fun q hq => sound.places q (hs ▸ .tail _ hq)⟩
    -- the run is at this place, or at one of the others
    have others : s.Open vs (Gets code parts start) → here = true ∨ s0.Open vs (Gets code parts start) := by
      rintro ⟨q, hq, r', there⟩
      rw [hs] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inl (hp.guard.unique there.guard)
      · exact .inr ⟨q, hq, r', there⟩
    have inside {i : Instr} (hd : code[p.index]?.bind Encoded.decode = some i) : p.index < code.length := by
      apply Classical.byContradiction
      intro hn
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hd
    split at h
    · cases h
    · -- `ret`
      rename_i hd
      cases h
      have hs : RV32.step code parts p.index ⟨r, start.mem⟩ =
          some (.exit ⟨read r 1#5 &&& 0xfffffffe#32, r, start.mem⟩) := by
        simp [RV32.step, hd]
      have there : ({ p with index := code.length } : Place).Holds vs (Gets code parts start) here r :=
        ⟨fun h => (hp.run h).exit (inside hd) hs, hp.guard, hp.row⟩
      obtain ⟨vs', le, sound', open'⟩ := arrive_holds sound0 there
      exact ⟨vs', le, sound', fun h => open' (others h)⟩
    · -- `j`
      rename_i offset hd
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨index, ht, rfl⟩ := h
      have hs : RV32.step code parts p.index ⟨r, start.mem⟩ = some (.at index ⟨r, start.mem⟩) := by
        simp [RV32.step, hd, ht]
      have there : ({ p with index } : Place).Holds vs (Gets code parts start) here r :=
        ⟨fun h => (hp.run h).at (inside hd) (target_lt ht) hs, hp.guard, hp.row⟩
      obtain ⟨vs', le, sound', open'⟩ := arrive_holds sound0 there
      exact ⟨vs', le, sound', fun h => open' (others h)⟩
    · -- a branch
      rename_i c a b offset hd
      split at h
      · cases h
      · rename_i index ht
        split at h
        · rename_i hnext
          have go : here = true → Gets code parts start
              (if c.eval (read r a) (read r b) then index else p.index + 1) r := by
            intro h
            have hs : RV32.step code parts p.index ⟨r, start.mem⟩ = some
                (.at (if c.eval (read r a) (read r b) then index else p.index + 1) ⟨r, start.mem⟩) := by
              cases hb : c.eval (read r a) (read r b) <;> simp [RV32.step, hd, ht, hb]
            refine (hp.run h).at (inside hd) ?_ hs
            split
            · exact target_lt ht
            · exact hnext
          split at h
          · rename_i taken htaken
            cases h
            cases decided_holds sound0 hp htaken
            have there : Place.Holds
                { p with index := if c.eval (read r a) (read r b) then index else p.index + 1 } vs
                (Gets code parts start) here r := ⟨go, hp.guard, hp.row⟩
            obtain ⟨vs', le, sound', open'⟩ := arrive_holds sound0 there
            exact ⟨vs', le, sound', fun h => open' (others h)⟩
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨taken, s1⟩, hcond, rfl⟩ := h
            obtain ⟨vs1, le1, sound1, places, hc⟩ := condition_holds sound0 hp hcond
            obtain ⟨vs2, le2, sound2, open2⟩ := fork_holds sound1 (hp.mono le1) hc go
            exact ⟨vs2, le1.trans le2, sound2,
              fun h => open2 ((others h).imp id fun h => h.mono le1 places)⟩
        · cases h
    · -- an instruction that calculates
      rename_i i hret hjump hbranch hd
      split at h
      · rename_i hnext
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        have hs : RV32.step code parts p.index ⟨r, start.mem⟩ =
            some (.at (p.index + 1) ⟨exec r i, start.mem⟩) := by
          cases i with
          | ret => exact absurd rfl hret
          | jump offset => exact absurd rfl (hjump offset)
          | branch c a b offset => exact absurd rfl (hbranch c a b offset)
          | load _ _ _ _ => cases ht
          | store _ _ _ _ => cases ht
          | reg | imm | lui => simp [RV32.step, hd]
        have ⟨sound1, fits⟩ := having_holds sound0 hp ht
        have le : vs <+: vs ++ newRows r i := List.prefix_append ..
        have there : ({ p with index := p.index + 1, row := t.row } : Place).Holds
            (vs ++ newRows r i) (Gets code parts start) here (exec r i) :=
          ⟨fun h => (hp.run h).at (inside hd) hnext hs, hp.guard.mono le,
            fun i rows hr => (fits rows hr).row i⟩
        obtain ⟨vs2, le2, sound2, open2⟩ := arrive_holds sound1 there
        exact ⟨vs2, le.trans le2, sound2,
          fun h => open2 ((others h).imp id fun h => h.mono le rfl)⟩
      · cases h

/--
What is true of code that was followed, for one input: with the numbers `vs` in the rows all clauses are
true, each place tells the truth about the run, and the run is at one of the places.
-/
structure Paths.Fits (s : Paths) (vs : List Word) (Here : Nat → Regs → Prop) : Prop where
  sound : s.Sound vs Here
  one : s.Open vs Here

theorem Paths.follow_fits {code : List Encoded} {parts : List Region} {start : RV32.State} {limit : Nat}
    {s' : Paths} (fits : s.Fits vs (Gets code parts start))
    (h : Paths.follow code (lines code) limit s = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Fits vs' (Gets code parts start) := by
  induction limit generalizing s vs with
  | zero =>
    cases h
    exact ⟨vs, List.prefix_rfl, fits⟩
  | succ limit ih =>
    unfold Paths.follow at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨vs, List.prefix_rfl, fits⟩
      · split at h
        · cases h
        · rename_i s1 hs
          rw [Paths.ready_eq] at h
          obtain ⟨vs1, le1, sound, one⟩ := step_holds fits.sound hs
          obtain ⟨vs2, le2, fits'⟩ := ih ⟨sound, one fits.one⟩ h
          exact ⟨vs2, le1.trans le2, fits'⟩

theorem Paths.giveUp_fits {code : List Encoded} {parts : List Region} {start : RV32.State}
    (fits : s.Fits vs (Gets code parts start)) : (s.giveUp code).Fits vs (Gets code parts start) := by
  unfold Paths.giveUp
  split
  · exact fits
  · rename_i p rest hs
    split
    · have moved {here : Bool} {r : Regs} (h : p.Holds vs (Gets code parts start) here r) :
          Place.Holds { p with index := code.length + 1 } vs (Gets code parts start) here r :=
        ⟨fun _ => Gets.nowhere, h.guard, h.row⟩
      have ⟨sound, q, hq, r, there⟩ := fits
      refine ⟨⟨sound.next, sound.families, sound.known, sound.results, sound.constants, sound.sums,
        sound.facts, fun q hq => ?_⟩, ?_⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact sound.places q (hs ▸ .tail _ hq)
        · cases List.mem_singleton.1 hq
          obtain ⟨here, r, h⟩ := sound.places p (hs ▸ .head _)
          exact ⟨here, r, moved h⟩
      · rw [hs] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨_, List.mem_append_right _ (.head _), r, moved there⟩
        · exact ⟨q, List.mem_append_left _ hq, r, there⟩
    · exact fits

theorem Paths.along_fits {code : List Encoded} {parts : List Region} {start : RV32.State} {plan : List Nat}
    {s' : Paths} (fits : s.Fits vs (Gets code parts start)) (h : s.along code (lines code) plan = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Fits vs' (Gets code parts start) := by
  induction plan generalizing s vs with
  | nil =>
    cases h
    exact ⟨vs, List.prefix_rfl, fits⟩
  | cons limit plan ih =>
    unfold Paths.along at h
    split at h
    · cases h
    · rename_i s1 hs
      obtain ⟨vs1, le1, fits1⟩ := follow_fits fits hs
      obtain ⟨vs2, le2, fits2⟩ := ih (giveUp_fits fits1) h
      exact ⟨vs2, le1.trans le2, fits2⟩

theorem Paths.start_fits {code : List Encoded} {parts : List Region} {start : RV32.State} {t : State}
    {facts : Index Fact} (h : Paths.start code t facts = some s) (next : t.next = vs.length)
    (fits : ∀ rows, Starts vs rows → t.Fits rows start.regs) (holds : ∀ d ∈ facts, d.Holds vs) :
    s.Fits vs (Gets code parts start) := by
  unfold Paths.start at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have hc : 0 ≠ code.length := by
      intro h
      exact hc (by simpa using List.eq_nil_of_length_eq_zero h.symm)
    have here : ({ index := 0, guard := ⟨t.row 0, 0, false⟩, row := t.row } : Place).Holds vs
        (Gets code parts start) true start.regs := by
      refine ⟨fun _ => ?_, ⟨by simp, fun rows hr => ?_⟩, fun i rows hr => (fits rows hr).row i⟩
      · unfold Gets
        rw [ite_eq_right hc]
        exact fun _ h => h
      · have : rows (t.row 0) = 0#32 := (fits rows hr).row 0#5
        simp [Lit.eval, this]
    refine ⟨⟨next, fun rows hr => (fits rows hr).families, fun rows hr => (fits rows hr).known,
      fun rows hr => (fits rows hr).results, fun rows hr => (fits rows hr).constants,
      fun rows hr => (fits rows hr).sums, holds, ?_⟩,
      ⟨_, .head _, start.regs, here⟩⟩
    intro q hq
    cases List.mem_singleton.1 hq
    exact ⟨true, start.regs, here⟩

end Matchmark.Prove.Sat
