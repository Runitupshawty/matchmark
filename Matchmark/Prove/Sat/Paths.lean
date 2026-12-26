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

`Paths.follow_fits` says: for every input there are numbers for the new rows with which all clauses are
true, and the run is at one of the places that are left.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- Where things stand when code is followed along all its ways. -/
structure Paths where
  /-- the open places, the one with the smallest index first, and no two with the same index -/
  places : List Place
  /-- the number of rows so far -/
  next : Nat
  families : List Family
  known : List Known
  results : List Result
  constants : List Constant

/-- What `step` needs to do an instruction, with the registers in these rows. -/
def Paths.state (s : Paths) (row : Nat → Nat) : State where
  row := row
  next := s.next
  families := s.families
  known := s.known
  results := s.results
  constants := s.constants

/-- The same places, with the rows, clauses and results of `t`. -/
def Paths.having (s : Paths) (t : State) : Paths where
  places := s.places
  next := t.next
  families := t.families
  known := t.known
  results := t.results
  constants := t.constants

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
    let (both, fs) := q.join p s.next
    { s with
      places := put both s.places
      next := s.next + (1 + (q.apart p).length)
      families := fs ++ s.families }

/-- A literal that says whether the branch is taken, and the state with the rows that it needs. -/
def Paths.condition (s : Paths) (p : Place) (c : Branch) (a b : Reg) : Option (Lit × Paths) :=
  let x := p.row a.toNat
  let y := p.row b.toNat
  let equal (value : Bool) :=
    some (⟨s.next + 1, 0, value⟩,
      { s with next := s.next + 2, families := equalFamilies x y s.next ++ s.families })
  -- a comparison whose result goes to `x0`
  let below (op : Op) (value : Bool) :=
    match step (s.state p.row) (.reg op 0#5 a b) with
    | none => none
    | some t =>
      (t.results.find? fun d => decide (d.Matches op x y)).map fun d => (⟨d.z, 0, value⟩, s.having t)
  match c with
  | .eq => equal true
  | .ne => equal false
  | .lt => below .slt true
  | .ge => below .slt false
  | .ltu => below .sltu true
  | .geu => below .sltu false

/-- From place `p` the run goes on at `taken` if `c` is true, and at `next` if it is false. -/
def Paths.fork (s : Paths) (p : Place) (c : Lit) (taken next : Nat) : Paths :=
  let (yes, no, fs) := p.split c taken next s.next
  ({ s with next := s.next + 2, families := fs ++ s.families }.arrive no).arrive yes

/--
Does one instruction, at the first of the open places. A `ret` leads to a place behind the last
instruction. `none` means that the model does not cover the instruction, or that it leads out of the code.
-/
def Paths.step (code : List Word) (s : Paths) : Option Paths :=
  match s.places with
  | [] => none
  | p :: rest =>
    let s := { s with places := rest }
    match code[p.index]?.bind decode with
    | none => none
    | some .ret => some (s.arrive { p with index := code.length })
    | some (.jump offset) =>
      (target code p.index offset).map fun index => s.arrive { p with index }
    | some (.branch c a b offset) =>
      match target code p.index offset, s.condition p c a b with
      | some index, some (taken, s) =>
        if p.index + 1 < code.length then some (s.fork p taken index (p.index + 1)) else none
      | _, _ => none
    | some i =>
      if p.index + 1 < code.length then
        (Sat.step (s.state p.row) i).map fun t =>
          (s.having t).arrive { p with index := p.index + 1, row := t.row }
      else none

/-- Goes on until nothing but the place behind the last instruction is open, for at most `limit` steps. -/
def Paths.follow (code : List Word) : Nat → Paths → Option Paths
  | 0, s => some s
  | limit + 1, s =>
    match s.places with
    | [] => none
    | p :: _ =>
      if p.index = code.length then some s
      else
        match s.step code with
        | none => none
        | some s => follow code limit s

/--
The start: one place, at the first instruction, with the registers in the rows of `t`. Its guard is always
true, because `x0` is zero.
-/
def Paths.start (code : List Word) (t : State) : Option Paths :=
  if code.isEmpty then none else some {
    places := [{ index := 0, guard := ⟨t.row 0, 0, false⟩, row := t.row }]
    next := t.next
    families := t.families
    known := t.known
    results := t.results
    constants := t.constants }

/-! ## What is true for one input -/

/-- The first rows hold the numbers `vs`. What comes behind them is open. -/
def Starts (vs : List Word) (rows : Nat → Word) : Prop :=
  ∀ q < vs.length, rows q = vs.getD q 0#32

/-- What is true of the first rows stays true when rows are added. -/
theorem Starts.of_append {vs more : List Word} {rows : Nat → Word} (h : Starts (vs ++ more) rows) :
    Starts vs rows := by
  intro q hq
  rw [h q (by simp; omega)]
  simp [List.getD, List.getElem?_append_left hq]

/-- What `more` puts behind them. -/
theorem Starts.behind {vs more : List Word} {rows : Nat → Word} (h : Starts (vs ++ more) rows) {j : Nat}
    (hj : j < more.length) : rows (vs.length + j) = more.getD j 0#32 := by
  rw [h _ (by simp; omega)]
  simp [List.getD, List.getElem?_append_right]

theorem starts_getD (vs : List Word) : Starts vs fun q => vs.getD q 0#32 := fun _ _ => rfl

/--
The run of the code that starts with the registers `start` gets to instruction `index` with the registers
`r`: what it ends with from there, it ends with from the start. Behind the last instruction it has returned.
-/
def Gets (code : List Word) (start : Regs) (index : Nat) (r : Regs) : Prop :=
  if index = code.length then Returns code ⟨read r 1#5 &&& 0xfffffffe#32, r⟩ 0 start
  else ∀ e, Returns code e index r → Returns code e 0 start

/-- One step further. -/
theorem Gets.at {code : List Word} {start r r' : Regs} {index index' : Nat} (h : Gets code start index r)
    (hi : index < code.length) (hi' : index' < code.length)
    (hs : RV32.step code index r = some (.at index' r')) : Gets code start index' r' := by
  unfold Gets at h ⊢
  rw [ite_eq_right (by omega)] at h ⊢
  exact fun e he => h e (.step hs he)

/-- A return leads behind the last instruction. -/
theorem Gets.exit {code : List Word} {start r : Regs} {index : Nat} (h : Gets code start index r)
    (hi : index < code.length)
    (hs : RV32.step code index r = some (.exit ⟨read r 1#5 &&& 0xfffffffe#32, r⟩)) :
    Gets code start code.length r := by
  unfold Gets at h ⊢
  rw [ite_eq_right (by omega)] at h
  rw [ite_eq_left rfl]
  exact h _ (.ret hs)

/--
With the numbers `vs` in the first rows, the guard of the place is `here`, and its rows hold the
registers `r`. If the guard is true, the run gets to the place with these registers.
-/
structure Place.Holds (p : Place) (vs : List Word) (Here : Nat → Regs → Prop) (here : Bool) (r : Regs) :
    Prop where
  bit : p.guard.bit < 32
  run : here = true → Here p.index r
  guard : ∀ rows, Starts vs rows → p.guard.eval rows = here
  row : ∀ rows, Starts vs rows → ∀ i : Reg, rows (p.row i.toNat) = read r i

theorem Place.Holds.append {p : Place} {vs more : List Word} {Here : Nat → Regs → Prop} {here : Bool}
    {r : Regs} (h : p.Holds vs Here here r) : p.Holds (vs ++ more) Here here r :=
  ⟨h.bit, h.run, fun rows hr => h.guard rows hr.of_append, fun rows hr => h.row rows hr.of_append⟩

/-- The numbers decide what the guard is. -/
theorem Place.Holds.unique {p : Place} {vs : List Word} {Here : Nat → Regs → Prop} {a b : Bool}
    {r r' : Regs} (ha : p.Holds vs Here a r) (hb : p.Holds vs Here b r') : a = b :=
  (ha.guard _ (starts_getD vs)).symm.trans (hb.guard _ (starts_getD vs))

/-- What is true for one input if the first rows hold `vs`. `Here` says where its run gets to. -/
structure Paths.Sound (s : Paths) (vs : List Word) (Here : Nat → Regs → Prop) : Prop where
  next : s.next = vs.length
  families : ∀ rows, Starts vs rows → ∀ f ∈ s.families, f.Holds rows
  known : ∀ rows, Starts vs rows → ∀ k ∈ s.known, k.Holds rows
  results : ∀ rows, Starts vs rows → ∀ d ∈ s.results, d.Holds rows
  constants : ∀ rows, Starts vs rows → ∀ c ∈ s.constants, c.Holds rows
  places : ∀ p ∈ s.places, ∃ here r, p.Holds vs Here here r

/-- The run is at one of the places. -/
def Paths.Open (s : Paths) (vs : List Word) (Here : Nat → Regs → Prop) : Prop :=
  ∃ p ∈ s.places, ∃ r, p.Holds vs Here true r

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

theorem Paths.arrive_holds {s : Paths} {p : Place} {vs : List Word} {Here : Nat → Regs → Prop}
    {here : Bool} {r : Regs} (sound : s.Sound vs Here) (hp : p.Holds vs Here here r) :
    ∃ more, (s.arrive p).Sound (vs ++ more) Here ∧
      (here = true ∨ s.Open vs Here → (s.arrive p).Open (vs ++ more) Here) := by
  unfold Paths.arrive
  split
  · rename_i hm
    refine ⟨[], ?_, ?_⟩ <;> rw [List.append_nil]
    · refine ⟨sound.next, sound.families, sound.known, sound.results, sound.constants, ?_⟩
      intro q hq
      rcases mem_put hq with rfl | hq
      · exact ⟨_, _, hp⟩
      · exact sound.places q hq
    · rintro (rfl | ⟨q, hq, r', h⟩)
      · exact ⟨p, mem_put_self _ _, r, hp⟩
      · rcases put_keeps (p := p) hq with hk | hf
        · exact ⟨q, hk, r', h⟩
        · unfold Paths.meeting at hm
          rw [hm] at hf
          cases hf
  · rename_i q hm
    unfold Paths.meeting at hm
    have hq := List.mem_of_find?_eq_some hm
    have same : q.index = p.index := by simpa using List.find?_some hm
    obtain ⟨there, r', hq'⟩ := sound.places q hq
    -- the numbers for the new rows
    let more : List Word := (if there || here then 1#32 else 0#32) ::
      (q.apart p).map fun i => if there then read r' (.ofNat 5 i) else read r (.ofNat 5 i)
    have small {i : Nat} (hi : i < 32) : (BitVec.ofNat 5 i).toNat = i := by
      simpa using Nat.mod_eq_of_lt hi
    have hmore (rows : Nat → Word) (hr : Starts vs rows) : q.joinRows p rows = more := by
      simp only [Place.joinRows, more, hq'.guard rows hr, hp.guard rows hr]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi := (Place.mem_apart.1 hi).1
      have h1 := hq'.row rows hr (.ofNat 5 i)
      have h2 := hp.row rows hr (.ofNat 5 i)
      rw [small hi] at h1 h2
      rw [h1, h2]
    have new (rows : Nat → Word) (hr : Starts (vs ++ more) rows) :
        ∀ j < (q.joinRows p rows).length, rows (s.next + j) = (q.joinRows p rows).getD j 0#32 := by
      rw [hmore rows hr.of_append, sound.next]
      exact fun j hj => hr.behind hj
    have both : (q.join p s.next).1.Holds (vs ++ more) Here (there || here)
        (if there then r' else r) := by
      refine ⟨by simp [Place.join], ?_, ?_, ?_⟩
      · intro h
        cases there with
        | true => exact hq'.run rfl
        | false =>
          have : here = true := by simpa using h
          simpa [Place.join, same] using hp.run this
      · intro rows hr
        have := (Place.join_holds (Here := fun _ _ => True) hq'.bit hp.bit same (new rows hr)).2.1
        rw [this, hq'.guard rows hr.of_append, hp.guard rows hr.of_append]
      · intro rows hr i
        have := Place.join_row (p := q) (q := p) i.isLt (new rows hr)
        rw [this, hq'.guard rows hr.of_append, hq'.row rows hr.of_append, hp.row rows hr.of_append]
        cases there <;> rfl
    refine ⟨more, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [sound.next, more, List.length_append, List.length_cons, List.length_map]
      omega
    · intro rows hr f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact (Place.join_holds (Here := fun _ _ => True) hq'.bit hp.bit same (new rows hr)).1 f hf
      · exact sound.families rows hr.of_append f hf
    · exact fun rows hr => sound.known rows hr.of_append
    · exact fun rows hr => sound.results rows hr.of_append
    · exact fun rows hr => sound.constants rows hr.of_append
    · intro a ha
      rcases mem_put ha with rfl | ha
      · exact ⟨_, _, both⟩
      · obtain ⟨b, r'', h⟩ := sound.places a ha
        exact ⟨b, r'', h.append⟩
    · rintro (rfl | ⟨a, ha, r'', h⟩)
      · exact ⟨_, mem_put_self _ _, _, by simpa using both⟩
      · rcases put_keeps (p := (q.join p s.next).1) ha with hk | hf
        · exact ⟨a, hk, r'', h.append⟩
        · have : some q = some a := by
            rw [← hm, ← hf]
            simp [Place.join, same]
          cases this
          have := hq'.unique h
          subst this
          exact ⟨_, mem_put_self _ _, _, by simpa using both⟩

/-- What `step` needs to know at a place. -/
theorem Paths.Sound.state {s : Paths} {p : Place} {vs : List Word} {Here : Nat → Regs → Prop}
    {here : Bool} {r : Regs} (sound : s.Sound vs Here) (hp : p.Holds vs Here here r)
    {rows : Nat → Word} (hr : Starts vs rows) : (s.state p.row).Fits rows r :=
  ⟨hp.row rows hr, sound.families rows hr, sound.known rows hr, sound.results rows hr,
    sound.constants rows hr⟩

/-- Open places stay open when rows are added. -/
theorem Paths.Open.append {s s' : Paths} {vs more : List Word} {Here : Nat → Regs → Prop}
    (h : s.Open vs Here) (same : s'.places = s.places) : s'.Open (vs ++ more) Here := by
  obtain ⟨p, hp, r, h⟩ := h
  exact ⟨p, same ▸ hp, r, h.append⟩

/-- An instruction that calculates puts its numbers in new rows, no matter whether the run gets there. -/
theorem Paths.having_holds {s : Paths} {p : Place} {t : State} {i : Instr} {vs : List Word}
    {Here : Nat → Regs → Prop} {here : Bool} {r : Regs} (sound : s.Sound vs Here)
    (hp : p.Holds vs Here here r) (h : Sat.step (s.state p.row) i = some t) :
    (s.having t).Sound (vs ++ newRows r i) Here ∧
      ∀ rows, Starts (vs ++ newRows r i) rows → t.Fits rows (exec r i) := by
  have fits (rows : Nat → Word) (hr : Starts (vs ++ newRows r i) rows) :=
    step_fits h (sound.state hp hr.of_append) fun j hj => by
      change rows (s.next + j) = _
      rw [sound.next]
      exact hr.behind hj
  refine ⟨⟨?_, fun rows hr => (fits rows hr).1.families, fun rows hr => (fits rows hr).1.known,
    fun rows hr => (fits rows hr).1.results, fun rows hr => (fits rows hr).1.constants, ?_⟩,
    fun rows hr => (fits rows hr).1⟩
  · have := (fits _ (starts_getD _)).2
    rw [List.length_append, ← sound.next]
    exact this
  · intro q hq
    obtain ⟨b, r', h⟩ := sound.places q hq
    exact ⟨b, r', h.append⟩

/-- A literal with the other sign says the opposite. -/
theorem Lit.eval_value (rows : Nat → Word) (row bit : Nat) (value : Bool) :
    Lit.eval rows ⟨row, bit, value⟩ = (Lit.eval rows ⟨row, bit, true⟩ == value) := by
  cases value <;> simp [Lit.eval]

theorem Paths.condition_holds {s s' : Paths} {p : Place} {c : Branch} {a b : Reg} {taken : Lit}
    {vs : List Word} {Here : Nat → Regs → Prop} {here : Bool} {r : Regs} (sound : s.Sound vs Here)
    (hp : p.Holds vs Here here r) (h : s.condition p c a b = some (taken, s')) :
    ∃ more, s'.Sound (vs ++ more) Here ∧ s'.places = s.places ∧ taken.bit < 32 ∧
      ∀ rows, Starts (vs ++ more) rows → taken.eval rows = c.eval (read r a) (read r b) := by
  -- `beq` and `bne`
  have equal (value : Bool)
      (hc : c.eval (read r a) (read r b) = (decide (read r a = read r b) == value))
      (h : (⟨s.next + 1, 0, value⟩, { s with
        next := s.next + 2
        families := equalFamilies (p.row a.toNat) (p.row b.toNat) s.next ++ s.families }) = (taken, s')) :
      ∃ more, s'.Sound (vs ++ more) Here ∧ s'.places = s.places ∧ taken.bit < 32 ∧
        ∀ rows, Starts (vs ++ more) rows → taken.eval rows = c.eval (read r a) (read r b) := by
    cases h
    let more : List Word :=
      [read r a ^^^ read r b, if read r a = read r b then 1#32 else 0#32]
    have new (rows : Nat → Word) (hr : Starts (vs ++ more) rows) :=
      equalFamilies_hold (rows := rows) (x := p.row a.toNat) (y := p.row b.toNat) (z := s.next)
        (by
          rw [hp.row rows hr.of_append, hp.row rows hr.of_append, sound.next]
          exact hr.behind (j := 0) (by simp [more]))
        (by
          rw [hp.row rows hr.of_append, hp.row rows hr.of_append, sound.next]
          exact hr.behind (j := 1) (by simp [more]))
    refine ⟨more, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by simp, ?_⟩
    · simp [more, sound.next]
    · intro rows hr f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact (new rows hr).1 f hf
      · exact sound.families rows hr.of_append f hf
    · exact fun rows hr => sound.known rows hr.of_append
    · exact fun rows hr => sound.results rows hr.of_append
    · exact fun rows hr => sound.constants rows hr.of_append
    · intro q hq
      obtain ⟨b, r', h⟩ := sound.places q hq
      exact ⟨b, r', h.append⟩
    · intro rows hr
      rw [Lit.eval_value, (new rows hr).2, hp.row rows hr.of_append, hp.row rows hr.of_append, hc]
  -- the other four
  have below (op : Op) (value : Bool)
      (hc : ∀ v, v = op.eval (read r a) (read r b) →
        (v.getLsbD 0 == value) = c.eval (read r a) (read r b))
      (h : (match Sat.step (s.state p.row) (.reg op 0#5 a b) with
        | none => none
        | some t => (t.results.find? fun d =>
            decide (d.Matches op (p.row a.toNat) (p.row b.toNat))).map fun d =>
              ((⟨d.z, 0, value⟩ : Lit), s.having t)) = some (taken, s')) :
      ∃ more, s'.Sound (vs ++ more) Here ∧ s'.places = s.places ∧ taken.bit < 32 ∧
        ∀ rows, Starts (vs ++ more) rows → taken.eval rows = c.eval (read r a) (read r b) := by
    split at h
    · cases h
    · rename_i t ht
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨d, hd, h⟩ := h
      cases h
      have ⟨sound', fits⟩ := having_holds sound hp ht
      refine ⟨_, sound', rfl, by simp, fun rows hr => hc _ ?_⟩
      have hm : d.Matches op (p.row a.toNat) (p.row b.toNat) := by
        simpa using List.find?_some hd
      have := Result.match_holds hm ((fits rows hr).results d (List.mem_of_find?_eq_some hd))
      rw [this, hp.row rows hr.of_append, hp.row rows hr.of_append]
  unfold Paths.condition at h
  cases c with
  | eq =>
    refine equal true ?_ (Option.some.inj h)
    by_cases he : read r a = read r b <;> simp [Branch.eval, he]
  | ne =>
    refine equal false ?_ (Option.some.inj h)
    by_cases he : read r a = read r b <;> simp [Branch.eval, he]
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
theorem Paths.fork_holds {s : Paths} {p : Place} {c : Lit} {taken next : Nat} {vs : List Word}
    {Here : Nat → Regs → Prop} {here cv : Bool} {r : Regs} (sound : s.Sound vs Here)
    (hp : p.Holds vs Here here r) (hc : c.bit < 32)
    (hv : ∀ rows, Starts vs rows → c.eval rows = cv)
    (go : here = true → Here (if cv then taken else next) r) :
    ∃ more, (s.fork p c taken next).Sound (vs ++ more) Here ∧
      (here = true ∨ s.Open vs Here → (s.fork p c taken next).Open (vs ++ more) Here) := by
  -- the two new guards
  let guards : List Word :=
    [if here && cv then 1#32 else 0#32, if here && !cv then 1#32 else 0#32]
  have split (rows : Nat → Word) (hr : Starts (vs ++ guards) rows) :=
    Place.split_holds (p := p) (c := c) (taken := taken) (next := next) (z := s.next) (rows := rows)
      (Here := fun _ _ => True) hp.bit hc
      (by
        rw [hp.guard rows hr.of_append, hv rows hr.of_append, sound.next]
        exact hr.behind (j := 0) (by simp [guards]))
      (by
        rw [hp.guard rows hr.of_append, hv rows hr.of_append, sound.next]
        exact hr.behind (j := 1) (by simp [guards]))
      (fun _ _ => trivial)
  let s1 : Paths := { s with
    next := s.next + 2, families := (p.split c taken next s.next).2.2 ++ s.families }
  have sound1 : s1.Sound (vs ++ guards) Here := by
    refine ⟨?_, ?_, fun rows hr => sound.known rows hr.of_append,
      fun rows hr => sound.results rows hr.of_append,
      fun rows hr => sound.constants rows hr.of_append, ?_⟩
    · simp [s1, guards, sound.next]
    · intro rows hr f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact (split rows hr).1 f hf
      · exact sound.families rows hr.of_append f hf
    · intro q hq
      obtain ⟨b, r', h⟩ := sound.places q hq
      exact ⟨b, r', h.append⟩
  have yes : (p.split c taken next s.next).1.Holds (vs ++ guards) Here (here && cv) r := by
    refine ⟨by simp [Place.split], ?_, ?_, fun rows hr => hp.row rows hr.of_append⟩
    · intro h
      simp only [Bool.and_eq_true] at h
      simpa [Place.split, h.2] using go h.1
    · intro rows hr
      rw [(split rows hr).2.1, hp.guard rows hr.of_append, hv rows hr.of_append]
  have no : (p.split c taken next s.next).2.1.Holds (vs ++ guards) Here (here && !cv) r := by
    refine ⟨by simp [Place.split], ?_, ?_, fun rows hr => hp.row rows hr.of_append⟩
    · intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simpa [Place.split, h.2] using go h.1
    · intro rows hr
      rw [(split rows hr).2.2.1, hp.guard rows hr.of_append, hv rows hr.of_append]
  obtain ⟨more, sound2, open2⟩ := arrive_holds sound1 no
  obtain ⟨more', sound3, open3⟩ := arrive_holds sound2 (yes.append (more := more))
  refine ⟨guards ++ (more ++ more'), ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc]
    exact sound3
  · intro h
    rw [← List.append_assoc, ← List.append_assoc]
    refine open3 ?_
    rcases h with rfl | h
    · cases cv with
      | true => exact .inl rfl
      | false => exact .inr (open2 (.inl rfl))
    · exact .inr (open2 (.inr (h.append rfl)))

theorem target_lt {code : List Word} {index j : Nat} {offset : Word}
    (h : target code index offset = some j) : j < code.length := by
  unfold target at h
  simp only at h
  split at h
  · cases h
    omega
  · cases h

theorem Paths.step_holds {code : List Word} {start : Regs} {s s' : Paths} {vs : List Word}
    (sound : s.Sound vs (Gets code start)) (h : s.step code = some s') :
    ∃ more, s'.Sound (vs ++ more) (Gets code start) ∧
      (s.Open vs (Gets code start) → s'.Open (vs ++ more) (Gets code start)) := by
  unfold Paths.step at h
  split at h
  · cases h
  · rename_i p rest hs
    obtain ⟨here, r, hp⟩ := sound.places p (hs ▸ .head _)
    let s0 : Paths := { s with places := rest }
    have sound0 : s0.Sound vs (Gets code start) :=
      ⟨sound.next, sound.families, sound.known, sound.results, sound.constants,
        fun q hq => sound.places q (hs ▸ .tail _ hq)⟩
    -- the run is at this place, or at one of the others
    have others : s.Open vs (Gets code start) → here = true ∨ s0.Open vs (Gets code start) := by
      rintro ⟨q, hq, r', there⟩
      rw [hs] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inl (hp.unique there)
      · exact .inr ⟨q, hq, r', there⟩
    simp only at h
    split at h
    · cases h
    · -- `ret`
      rename_i hd
      cases h
      have hi : p.index < code.length := by
        apply Classical.byContradiction
        intro hn
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hd
      have hs : RV32.step code p.index r = some (.exit ⟨read r 1#5 &&& 0xfffffffe#32, r⟩) := by
        simp [RV32.step, hd]
      have there : ({ p with index := code.length } : Place).Holds vs (Gets code start) here r :=
        ⟨hp.bit, fun h => (hp.run h).exit hi hs, hp.guard, hp.row⟩
      obtain ⟨more, sound', open'⟩ := arrive_holds sound0 there
      exact ⟨more, sound', fun h => open' (others h)⟩
    · -- `j`
      rename_i offset hd
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨index, ht, rfl⟩ := h
      have hi : p.index < code.length := by
        apply Classical.byContradiction
        intro hn
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hd
      have hs : RV32.step code p.index r = some (.at index r) := by
        simp [RV32.step, hd, ht]
      have there : ({ p with index } : Place).Holds vs (Gets code start) here r :=
        ⟨hp.bit, fun h => (hp.run h).at hi (target_lt ht) hs, hp.guard, hp.row⟩
      obtain ⟨more, sound', open'⟩ := arrive_holds sound0 there
      exact ⟨more, sound', fun h => open' (others h)⟩
    · -- a branch
      rename_i c a b offset hd
      split at h
      · rename_i index taken s1 ht hcond
        split at h
        · rename_i hnext
          cases h
          have hi : p.index < code.length := by omega
          obtain ⟨more, sound1, places, hbit, hval⟩ := condition_holds sound0 hp hcond
          have go : here = true → Gets code start
              (if c.eval (read r a) (read r b) then index else p.index + 1) r := by
            intro h
            have hs : RV32.step code p.index r = some
                (.at (if c.eval (read r a) (read r b) then index else p.index + 1) r) := by
              cases hb : c.eval (read r a) (read r b) <;> simp [RV32.step, hd, ht, hb]
            refine (hp.run h).at hi ?_ hs
            split
            · exact target_lt ht
            · exact hnext
          obtain ⟨more', sound2, open2⟩ := fork_holds sound1 (hp.append (more := more)) hbit hval go
          refine ⟨more ++ more', ?_, fun h => ?_⟩
          · rw [← List.append_assoc]
            exact sound2
          · rw [← List.append_assoc]
            exact open2 ((others h).imp id fun h => h.append places)
        · cases h
      · cases h
    · -- an instruction that calculates
      rename_i i hret hjump hbranch hd
      split at h
      · rename_i hnext
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        have hi : p.index < code.length := by omega
        have hs : RV32.step code p.index r = some (.at (p.index + 1) (exec r i)) := by
          cases i with
          | ret => exact absurd rfl hret
          | jump offset => exact absurd rfl (hjump offset)
          | branch c a b offset => exact absurd rfl (hbranch c a b offset)
          | reg | imm | lui => simp [RV32.step, hd]
        have ⟨sound1, fits⟩ := having_holds sound0 hp ht
        have there : ({ p with index := p.index + 1, row := t.row } : Place).Holds
            (vs ++ newRows r i) (Gets code start) here (exec r i) :=
          ⟨hp.bit, fun h => (hp.run h).at hi hnext hs, fun rows hr => hp.guard rows hr.of_append,
            fun rows hr => (fits rows hr).row⟩
        obtain ⟨more, sound2, open2⟩ := arrive_holds sound1 there
        refine ⟨newRows r i ++ more, ?_, fun h => ?_⟩
        · rw [← List.append_assoc]
          exact sound2
        · rw [← List.append_assoc]
          exact open2 ((others h).imp id fun h => h.append rfl)
      · cases h

/--
What is true of code that was followed, for one input: with the numbers `vs` in the rows all clauses are
true, each place tells the truth about the run, and the run is at one of the places.
-/
structure Paths.Fits (s : Paths) (vs : List Word) (Here : Nat → Regs → Prop) : Prop where
  sound : s.Sound vs Here
  one : s.Open vs Here

theorem Paths.follow_fits {code : List Word} {start : Regs} {limit : Nat} {s s' : Paths}
    {vs : List Word} (fits : s.Fits vs (Gets code start)) (h : Paths.follow code limit s = some s') :
    ∃ more, s'.Fits (vs ++ more) (Gets code start) := by
  induction limit generalizing s vs with
  | zero =>
    cases h
    exact ⟨[], by rwa [List.append_nil]⟩
  | succ limit ih =>
    unfold Paths.follow at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨[], by rwa [List.append_nil]⟩
      · split at h
        · cases h
        · rename_i s1 hs
          obtain ⟨more, sound, one⟩ := step_holds fits.sound hs
          obtain ⟨more', fits'⟩ := ih ⟨sound, one fits.one⟩ h
          exact ⟨more ++ more', by rwa [← List.append_assoc]⟩

theorem Paths.start_fits {code : List Word} {t : State} {s : Paths} {vs : List Word} {r : Regs}
    (h : Paths.start code t = some s) (next : t.next = vs.length)
    (fits : ∀ rows, Starts vs rows → t.Fits rows r) : s.Fits vs (Gets code r) := by
  unfold Paths.start at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have hc : 0 ≠ code.length := by
      intro h
      exact hc (by simpa using List.eq_nil_of_length_eq_zero h.symm)
    have here : ({ index := 0, guard := ⟨t.row 0, 0, false⟩, row := t.row } : Place).Holds vs
        (Gets code r) true r := by
      refine ⟨by simp, fun _ => ?_, fun rows hr => ?_, fun rows hr => (fits rows hr).row⟩
      · unfold Gets
        rw [ite_eq_right hc]
        exact fun _ h => h
      · have : rows (t.row 0) = 0#32 := (fits rows hr).row 0#5
        simp [Lit.eval, this]
    refine ⟨⟨next, fun rows hr => (fits rows hr).families, fun rows hr => (fits rows hr).known,
      fun rows hr => (fits rows hr).results, fun rows hr => (fits rows hr).constants, ?_⟩,
      ⟨_, .head _, r, here⟩⟩
    intro q hq
    cases List.mem_singleton.1 hq
    exact ⟨true, r, here⟩

end Matchmark.Prove.Sat
