/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory
import Matchmark.Prove.Sat.Choice
import Matchmark.Prove.Sat.Step

/-!
# Open places, and what is remembered on the way to them

Code with branches is followed along all its ways. A place says where one of them has got to: the next
instruction, the rows that hold the registers and the cells of memory, and a guard, which is true if the run
is there.

Where ways part and meet, new numbers are needed: whether two registers hold the same, whether a guard and
a condition are both true, and which of two rows counts. `Paths` remembers all of them. Whoever asks for
the same once more gets the same row again, without new clauses. So two pieces of code that decide the same
end up with the same rows, and nothing is left to prove about them.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- How far one way through the code has got. -/
structure Place where
  /-- the next instruction -/
  index : Nat
  /-- when this place goes on: that of all open places with the smallest number is the next one -/
  turn : Nat := index
  /-- a literal that is true if the run got here -/
  guard : Lit
  /-- the rows that hold the registers and the cells of memory, if the run got here -/
  row : Rows

/-- What a row was made for. -/
inductive Fact where
  /-- bit 0 of row `z` is one if rows `x` and `y` hold the same -/
  | equal (x y z : Nat)
  /-- `out` is true if `a` and `b` are -/
  | both (a b out : Lit)
  /-- row `w` holds what row `x` holds if `c` is true, and otherwise what row `y` holds -/
  | choice (c : Lit) (x y w : Nat)
  /-- row `z` holds byte `k` of row `x` -/
  | byte (x k z : Nat)

/-- Where things stand when code is followed along all its ways. -/
structure Paths where
  /-- the open places in the order of their turns, and no two with the same index and the same turn -/
  places : List Place
  /-- the number of rows so far -/
  next : Nat
  families : List Family
  known : List Known
  results : Index Result
  sums : Index Summed
  /--
  by the sum of the rows that they depend on, those about two guards also by the row of `out`, and those about
  bytes by `x + k`
  -/
  facts : Index Fact

/-- A literal that is true if two rows hold the same. -/
def Paths.equal (s : Paths) (x y : Nat) : Lit × Paths :=
  let found := (s.facts.get (x + y)).findSome? fun
    | .equal x' y' z => if (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) then some z else none
    | _ => none
  match found with
  | some z => (⟨z, 0, true⟩, s)
  | none =>
    (⟨s.next + 1, 0, true⟩, { s with
      next := s.next + 2
      families := equalFamilies x y s.next ++ s.families
      facts := s.facts.add (.equal x y (s.next + 1)) (x + y) })

/-- A literal that is true if both of these are. -/
def Paths.both (s : Paths) (a b : Lit) : Lit × Paths :=
  let found := (s.facts.get (a.row + b.row)).findSome? fun
    | .both a' b' out => if (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) then some out else none
    | _ => none
  match found with
  | some out => (out, s)
  | none =>
    let fact := .both a b ⟨s.next, 0, true⟩
    (⟨s.next, 0, true⟩, { s with
      next := s.next + 1
      families := bitBothFamilies a b ⟨s.next, 0, true⟩ ++ s.families
      facts := (s.facts.add fact (a.row + b.row)).add fact s.next })

/-- The number in row `x`, if it is the same in every run. -/
def Paths.constant (s : Paths) (x : Nat) : Option Word := (Total.ofRow s.sums x).bind Total.number

/--
A row that holds what row `x` holds if `c` is true, and otherwise what row `y` holds. If both hold numbers that
are the same in every run, as the cells of a table with given numbers do, the bits in which these are the same
are known, and only the others get clauses.
-/
def Paths.choose (s : Paths) (c : Lit) (x y : Nat) : Nat × Paths :=
  if x = y then (x, s) else
    let found := (s.facts.get (c.row + (x + y))).findSome? fun
      | .choice c' x' y' w =>
        if (c' = c ∧ x' = x ∧ y' = y) ∨ (c' = c.flip ∧ x' = y ∧ y' = x) then some w else none
      | _ => none
    match found with
    | some w => (w, s)
    | none =>
      let facts := s.facts.add (.choice c x y s.next) (c.row + (x + y))
      match s.constant x, s.constant y with
      | some a, some b =>
        (s.next, { s with
          next := s.next + 1
          families := numberChoiceFamilies c a b s.next ++ s.families
          known := choiceKnown a b s.next :: s.known
          facts })
      | _, _ =>
        (s.next, { s with
          next := s.next + 1
          families := choiceFamilies c x y s.next ++ s.families
          facts })

/-- For each of these places a row that holds it: the one from `a` if `c` is true, otherwise from `b`. -/
def Paths.chooseAll (s : Paths) (c : Lit) (a b : Nat → Nat) : List Nat → List Nat × Paths
  | [] => ([], s)
  | i :: rest =>
    let (w, s) := s.choose c (a i) (b i)
    let (ws, s) := s.chooseAll c a b rest
    -- most of them only keep their row, again and again
    (ready w fun w => w :: ws, s)

/-- The two literals from which `both` made this one. -/
def Paths.parts (s : Paths) (l : Lit) : Option (Lit × Lit) :=
  (s.facts.get l.row).findSome? fun
    | .both a b out => if out = l then some (a, b) else none
    | _ => none

/--
For two places that become one, with the guards `g` and `h`: a literal to choose by, and the guard of the
new place. If the two ways parted at one branch and meet again, these are the condition of that branch and
the guard from before it.
-/
def Paths.either (s : Paths) (g h : Lit) : Lit × Lit × Paths :=
  let parted := match s.parts g, s.parts h with
    | some (a, c), some (a', c') => if a' = a ∧ c' = c.flip then some (c, a) else none
    | _, _ => none
  match parted with
  | some (c, guard) => (c, guard, s)
  | none =>
    let (neither, s) := s.both g.flip h.flip
    -- the older of the two guards decides, no matter which place was there first
    (if h.row < g.row then h.flip else g, neither.flip, s)

/-! ## What is true for one input -/

/-- The first rows hold the numbers `vs`. What comes behind them is open. -/
def Starts (vs : List Word) (rows : Nat → Word) : Prop :=
  ∀ q < vs.length, rows q = vs.getD q 0#32

/-- What is true of the first rows stays true when rows are added. -/
theorem Starts.of_prefix {vs vs' : List Word} {rows : Nat → Word} (h : Starts vs' rows)
    (le : vs <+: vs') : Starts vs rows := by
  obtain ⟨more, rfl⟩ := le
  intro q hq
  rw [h q (by simp; omega)]
  simp [List.getD, List.getElem?_append_left hq]

/-- What `more` puts behind them. -/
theorem Starts.behind {vs more : List Word} {rows : Nat → Word} (h : Starts (vs ++ more) rows) {j : Nat}
    (hj : j < more.length) : rows (vs.length + j) = more.getD j 0#32 := by
  rw [h _ (by simp; omega)]
  simp [List.getD, List.getElem?_append_right]

theorem starts_getD (vs : List Word) : Starts vs fun q => vs.getD q 0#32 := fun _ _ => rfl

/-- With the numbers `vs` in the first rows, row `x` holds `v`. -/
def Puts (vs : List Word) (x : Nat) (v : Word) : Prop := ∀ rows, Starts vs rows → rows x = v

theorem Puts.mono {vs vs' : List Word} {x : Nat} {v : Word} (h : Puts vs x v) (le : vs <+: vs') :
    Puts vs' x v := fun rows hr => h rows (hr.of_prefix le)

theorem Puts.unique {vs : List Word} {x : Nat} {v w : Word} (hv : Puts vs x v) (hw : Puts vs x w) :
    v = w := (hv _ (starts_getD vs)).symm.trans (hw _ (starts_getD vs))

/-- With the numbers `vs` in the first rows, the literal is `v`. -/
structure Settles (vs : List Word) (l : Lit) (v : Bool) : Prop where
  bit : l.bit < 32
  eval : ∀ rows, Starts vs rows → l.eval rows = v

theorem Settles.mono {vs vs' : List Word} {l : Lit} {v : Bool} (h : Settles vs l v) (le : vs <+: vs') :
    Settles vs' l v := ⟨h.bit, fun rows hr => h.eval rows (hr.of_prefix le)⟩

theorem Settles.unique {vs : List Word} {l : Lit} {v w : Bool} (hv : Settles vs l v)
    (hw : Settles vs l w) : v = w :=
  (hv.eval _ (starts_getD vs)).symm.trans (hw.eval _ (starts_getD vs))

theorem Settles.flip {vs : List Word} {l : Lit} {v : Bool} (h : Settles vs l v) :
    Settles vs l.flip (!v) :=
  ⟨h.bit, fun rows hr => by rw [Lit.eval_flip, h.eval rows hr]⟩

def Fact.Holds (vs : List Word) : Fact → Prop
  | .equal x y z => ∃ v w, Puts vs x v ∧ Puts vs y w ∧ Settles vs ⟨z, 0, true⟩ (decide (v = w))
  | .both a b out => ∃ v w, Settles vs a v ∧ Settles vs b w ∧ Settles vs out (v && w)
  | .choice c x y w => ∃ chosen a b, Settles vs c chosen ∧ Puts vs x a ∧ Puts vs y b ∧
      Puts vs w (if chosen then a else b)
  | .byte x k z => ∃ v, Puts vs x v ∧ Puts vs z (byteOf v k)

theorem Fact.Holds.mono {vs vs' : List Word} {d : Fact} (h : d.Holds vs) (le : vs <+: vs') :
    d.Holds vs' := by
  cases d with
  | equal =>
    obtain ⟨v, w, h1, h2, h3⟩ := h
    exact ⟨v, w, h1.mono le, h2.mono le, h3.mono le⟩
  | both =>
    obtain ⟨v, w, h1, h2, h3⟩ := h
    exact ⟨v, w, h1.mono le, h2.mono le, h3.mono le⟩
  | choice =>
    obtain ⟨chosen, a, b, h1, h2, h3, h4⟩ := h
    exact ⟨chosen, a, b, h1.mono le, h2.mono le, h3.mono le, h4.mono le⟩
  | byte =>
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, h1.mono le, h2.mono le⟩

/-- What the rows of a place are about, for one input. -/
structure Course where
  /-- the address of each cell, and how many bytes it has -/
  cells : List (Word × Nat)
  /-- the run gets to the instruction with this index, in this state -/
  Here : Nat → RV32.State → Prop

/-- What is in place `i`: a register, or behind the 32 registers the bytes of a cell. -/
def held (cells : List (Word × Nat)) (now : RV32.State) (i : Nat) : Word :=
  if i < 32 then read now.regs (.ofNat 5 i) else
    readMem now.mem (cells.getD (i - 32) (0#32, 0)).1 (cells.getD (i - 32) (0#32, 0)).2

theorem held_reg (cells : List (Word × Nat)) (now : RV32.State) (i : Reg) :
    held cells now i.toNat = read now.regs i := by
  simp [held, i.isLt]

theorem held_cell {cells : List (Word × Nat)} (now : RV32.State) {i : Nat} {address : Word} {n : Nat}
    (h : cells[i]? = some (address, n)) : held cells now (32 + i) = readMem now.mem address n := by
  rw [held, ite_eq_right (by omega)]
  simp [List.getD, h]

/--
With the numbers `vs` in the first rows, the guard of the place is `here`, and its rows hold the registers
and cells of the state `now`. If the guard is true, the run gets to the place in this state.
-/
structure Place.Holds (p : Place) (vs : List Word) (course : Course) (here : Bool) (now : RV32.State) :
    Prop where
  run : here = true → course.Here p.index now
  guard : Settles vs p.guard here
  row : ∀ i < 32 + course.cells.length, Puts vs (p.row i) (held course.cells now i)

theorem Place.Holds.reg {p : Place} {vs : List Word} {course : Course} {here : Bool} {now : RV32.State}
    (h : p.Holds vs course here now) (i : Reg) : Puts vs (p.row i.toNat) (read now.regs i) :=
  held_reg course.cells now i ▸ h.row i.toNat (Nat.lt_add_right _ i.isLt)

theorem Place.Holds.cell {p : Place} {vs : List Word} {course : Course} {here : Bool} {now : RV32.State}
    (h : p.Holds vs course here now) {i : Nat} {address : Word} {n : Nat}
    (hi : course.cells[i]? = some (address, n)) : Puts vs (p.row (32 + i)) (readMem now.mem address n) := by
  have := (List.getElem?_eq_some_iff.1 hi).1
  exact held_cell now hi ▸ h.row (32 + i) (by omega)

/-- What `Place.Holds` says about the rows, for the registers and for the cells. -/
theorem holds_rows {vs : List Word} {cells : List (Word × Nat)} {now : RV32.State} {row : Nat → Nat}
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read now.regs i))
    (cell : ∀ i address n, cells[i]? = some (address, n) → Puts vs (row (32 + i)) (readMem now.mem address n)) :
    ∀ i < 32 + cells.length, Puts vs (row i) (held cells now i) := by
  intro i hi
  by_cases h : i < 32
  · have hr := regs (.ofNat 5 i)
    rw [← held_reg cells now] at hr
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] using hr
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have hj : cells[j]? = some (cells[j].1, cells[j].2) := List.getElem?_eq_getElem (by omega)
    exact held_cell now hj ▸ cell j _ _ hj

theorem Place.Holds.mono {p : Place} {vs vs' : List Word} {course : Course} {here : Bool}
    {now : RV32.State} (h : p.Holds vs course here now) (le : vs <+: vs') : p.Holds vs' course here now :=
  ⟨h.run, h.guard.mono le, fun i hi => (h.row i hi).mono le⟩

/-- What is true for one input if the first rows hold `vs`. -/
structure Paths.Sound (s : Paths) (vs : List Word) (course : Course) : Prop where
  next : s.next = vs.length
  families : ∀ rows, Starts vs rows → ∀ f ∈ s.families, f.Holds rows
  known : ∀ rows, Starts vs rows → ∀ k ∈ s.known, k.Holds rows
  results : ∀ rows, Starts vs rows → ∀ d ∈ s.results, d.Holds rows
  sums : ∀ rows, Starts vs rows → ∀ o ∈ s.sums, o.Holds rows
  facts : ∀ d ∈ s.facts, d.Holds vs
  places : ∀ p ∈ s.places, ∃ here now, p.Holds vs course here now

/-- The run is at one of the places. -/
def Paths.Open (s : Paths) (vs : List Word) (course : Course) : Prop :=
  ∃ p ∈ s.places, ∃ now, p.Holds vs course true now

/-- Open places stay open when rows are added. -/
theorem Paths.Open.mono {s s' : Paths} {vs vs' : List Word} {course : Course}
    (h : s.Open vs course) (le : vs <+: vs') (same : s'.places = s.places) : s'.Open vs' course := by
  obtain ⟨p, hp, now, h⟩ := h
  exact ⟨p, same ▸ hp, now, h.mono le⟩

/-! ### New rows -/

variable {s : Paths} {vs : List Word} {course : Course}

/-- Rows are added that hold `more`, with all that is true of these numbers. -/
theorem Paths.Sound.more (sound : s.Sound vs course) {more : List Word} {fs : List Family} {ks : List Known}
    {sums : Index Summed} {facts : Index Fact}
    (families : ∀ rows, Starts (vs ++ more) rows → ∀ f ∈ fs, f.Holds rows)
    (known : ∀ rows, Starts (vs ++ more) rows → ∀ k ∈ ks, k.Holds rows)
    (totals : ∀ rows, Starts (vs ++ more) rows → ∀ o ∈ sums, o.Holds rows)
    (new : ∀ d ∈ facts, d.Holds (vs ++ more) ∨ d ∈ s.facts) :
    Paths.Sound { s with
      next := s.next + more.length
      families := fs ++ s.families
      known := ks ++ s.known
      sums
      facts } (vs ++ more) course := by
  have le : vs <+: vs ++ more := List.prefix_append ..
  refine ⟨by simp [sound.next], fun rows hr f hf => ?_, fun rows hr k hk => ?_,
    fun rows hr => sound.results rows (hr.of_prefix le), totals, fun d hd => ?_, fun p hp => ?_⟩
  · exact (List.mem_append.1 hf).elim (families rows hr f) (sound.families rows (hr.of_prefix le) f)
  · exact (List.mem_append.1 hk).elim (known rows hr k) (sound.known rows (hr.of_prefix le) k)
  · exact (new d hd).elim id fun hd => (sound.facts d hd).mono le
  · obtain ⟨here, now, h⟩ := sound.places p hp
    exact ⟨here, now, h.mono le⟩

/-- Rows are added that hold `more`, with clauses and facts that are true of these numbers. -/
theorem Paths.Sound.add (sound : s.Sound vs course) {more : List Word} {fs : List Family}
    {facts : Index Fact} (families : ∀ rows, Starts (vs ++ more) rows → ∀ f ∈ fs, f.Holds rows)
    (new : ∀ d ∈ facts, d.Holds (vs ++ more) ∨ d ∈ s.facts) :
    Paths.Sound { s with
      next := s.next + more.length
      families := fs ++ s.families
      facts } (vs ++ more) course :=
  sound.more (ks := []) families (fun _ _ _ h => nomatch h)
    (fun rows hr => sound.sums rows (hr.of_prefix (List.prefix_append ..))) new

theorem Paths.equal_holds {x y : Nat} {v w : Word} (sound : s.Sound vs course) (hx : Puts vs x v)
    (hy : Puts vs y w) :
    ∃ vs', vs <+: vs' ∧ (s.equal x y).2.Sound vs' course ∧ (s.equal x y).2.places = s.places ∧
      Settles vs' (s.equal x y).1 (decide (v = w)) := by
  unfold Paths.equal
  simp only
  split
  · rename_i z found
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    obtain ⟨d, hd, hf⟩ := List.exists_of_findSome?_eq_some found
    split at hf
    · split at hf
      · rename_i same
        cases hf
        obtain ⟨v', w', hx', hy', hz⟩ := sound.facts _ (Index.mem_of_mem_get hd)
        rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [hx.unique hx', hy.unique hy']
        · rw [hx.unique hy', hy.unique hx']
          simpa only [eq_comm] using hz
      · cases hf
    · cases hf
  · let more : List Word := [v ^^^ w, if v = w then 1#32 else 0#32]
    have le : vs <+: vs ++ more := List.prefix_append ..
    have new (rows : Nat → Word) (hr : Starts (vs ++ more) rows) :=
      equalFamilies_hold (rows := rows) (x := x) (y := y) (z := s.next)
        (by
          rw [hx.mono le rows hr, hy.mono le rows hr, sound.next]
          exact hr.behind (j := 0) (by simp [more]))
        (by
          rw [hx.mono le rows hr, hy.mono le rows hr, sound.next]
          exact hr.behind (j := 1) (by simp [more]))
    have hz : Settles (vs ++ more) ⟨s.next + 1, 0, true⟩ (decide (v = w)) :=
      ⟨by simp, fun rows hr => by rw [(new rows hr).2, hx.mono le rows hr, hy.mono le rows hr]⟩
    refine ⟨_, le, sound.add (more := more) (fun rows hr => (new rows hr).1) ?_, rfl, hz⟩
    intro d hd
    refine (Index.mem_add hd).imp_left ?_
    rintro rfl
    exact ⟨v, w, hx.mono le, hy.mono le, hz⟩

theorem Paths.both_holds {a b : Lit} {v w : Bool} (sound : s.Sound vs course) (ha : Settles vs a v)
    (hb : Settles vs b w) :
    ∃ vs', vs <+: vs' ∧ (s.both a b).2.Sound vs' course ∧ (s.both a b).2.places = s.places ∧
      Settles vs' (s.both a b).1 (v && w) := by
  unfold Paths.both
  simp only
  split
  · rename_i out found
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    obtain ⟨d, hd, hf⟩ := List.exists_of_findSome?_eq_some found
    split at hf
    · split at hf
      · rename_i same
        cases hf
        obtain ⟨v', w', ha', hb', ho⟩ := sound.facts _ (Index.mem_of_mem_get hd)
        rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [ha.unique ha', hb.unique hb']
        · rwa [ha.unique hb', hb.unique ha', Bool.and_comm]
      · cases hf
    · cases hf
  · let more : List Word := [if v && w then 1#32 else 0#32]
    have le : vs <+: vs ++ more := List.prefix_append ..
    have ho : Settles (vs ++ more) ⟨s.next, 0, true⟩ (v && w) := by
      refine ⟨by simp, fun rows hr => ?_⟩
      have : rows s.next = if v && w then 1#32 else 0#32 := by
        rw [sound.next]
        exact hr.behind (j := 0) (by simp [more])
      cases v <;> cases w <;> simp [Lit.eval, this]
    refine ⟨_, le, sound.add (more := more) (fun rows hr => ?_) ?_, rfl, ho⟩
    · refine bitBothFamilies_hold ha.bit hb.bit ho.bit ?_
      rw [ho.eval rows hr, (ha.mono le).eval rows hr, (hb.mono le).eval rows hr]
    · have fact : (Fact.both a b ⟨s.next, 0, true⟩).Holds (vs ++ more) :=
        ⟨v, w, ha.mono le, hb.mono le, ho⟩
      intro d hd
      rcases Index.mem_add hd with rfl | hd
      · exact .inl fact
      · refine (Index.mem_add hd).imp_left ?_
        rintro rfl
        exact fact

theorem Paths.choose_holds {c : Lit} {x y : Nat} {chosen : Bool} {v w : Word} (sound : s.Sound vs course)
    (hc : Settles vs c chosen) (hx : Puts vs x v) (hy : Puts vs y w) :
    ∃ vs', vs <+: vs' ∧ (s.choose c x y).2.Sound vs' course ∧ (s.choose c x y).2.places = s.places ∧
      Puts vs' (s.choose c x y).1 (if chosen then v else w) := by
  unfold Paths.choose
  split
  · rename_i same
    subst same
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    cases hx.unique hy
    simpa using hx
  simp only
  split
  · rename_i z found
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    obtain ⟨d, hd, hf⟩ := List.exists_of_findSome?_eq_some found
    split at hf
    · split at hf
      · rename_i same
        cases hf
        obtain ⟨chosen', v', w', hc', hx', hy', hz⟩ := sound.facts _ (Index.mem_of_mem_get hd)
        rcases same with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rwa [hc.unique hc', hx.unique hx', hy.unique hy']
        · rw [hx.unique hy', hy.unique hx']
          have := hc.flip.unique hc'
          subst this
          cases chosen <;> simpa using hz
      · cases hf
    · cases hf
  · let more : List Word := [if chosen then v else w]
    have le : vs <+: vs ++ more := List.prefix_append ..
    have hz : Puts (vs ++ more) s.next (if chosen then v else w) := fun rows hr => by
      rw [sound.next]
      exact hr.behind (j := 0) (by simp [more])
    have new : ∀ d ∈ s.facts.add (.choice c x y s.next) (c.row + (x + y)),
        d.Holds (vs ++ more) ∨ d ∈ s.facts := by
      intro d hd
      refine (Index.mem_add hd).imp_left ?_
      rintro rfl
      exact ⟨chosen, v, w, hc.mono le, hx.mono le, hy.mono le, hz⟩
    split
    · rename_i a b ha hb
      have number {z : Nat} {u n : Word} (hu : Puts vs z u) (hn : s.constant z = some n) : u = n := by
        obtain ⟨t, ht, hn⟩ := Option.bind_eq_some_iff.1 hn
        have hr := starts_getD vs
        rw [← hu _ hr, Total.ofRow_holds (sound.sums _ hr) ht, Total.number_holds hn]
      cases number hx ha
      cases number hy hb
      refine ⟨_, le, sound.more (more := more) (ks := [choiceKnown v w s.next]) (fun rows hr => ?_)
        (fun rows hr => ?_) (fun rows hr => sound.sums rows (hr.of_prefix le)) new, rfl, hz⟩
      · refine numberChoiceFamilies_hold hc.bit ?_
        rw [hz rows hr, (hc.mono le).eval rows hr]
      · intro k hk
        rw [List.mem_singleton.1 hk]
        exact choiceKnown_holds (hz rows hr)
    · refine ⟨_, le, sound.add (more := more) (fun rows hr => ?_) new, rfl, hz⟩
      refine choiceFamilies_hold hc.bit ?_
      rw [hz rows hr, (hc.mono le).eval rows hr, hx.mono le rows hr, hy.mono le rows hr]

theorem Paths.chooseAll_holds {c : Lit} {a b : Nat → Nat} {regs : List Nat} {chosen : Bool}
    {va vb : Nat → Word} (sound : s.Sound vs course) (hc : Settles vs c chosen)
    (ha : ∀ i ∈ regs, Puts vs (a i) (va i)) (hb : ∀ i ∈ regs, Puts vs (b i) (vb i)) :
    ∃ vs', vs <+: vs' ∧ (s.chooseAll c a b regs).2.Sound vs' course ∧
      (s.chooseAll c a b regs).2.places = s.places ∧
      ∀ k i, regs[k]? = some i →
        Puts vs' ((s.chooseAll c a b regs).1.getD k 0) (if chosen then va i else vb i) := by
  induction regs generalizing s vs with
  | nil => exact ⟨vs, List.prefix_rfl, sound, rfl, by simp⟩
  | cons i rest ih =>
    obtain ⟨vs1, le1, sound1, places1, h1⟩ := choose_holds sound hc (ha i (.head _)) (hb i (.head _))
    obtain ⟨vs2, le2, sound2, places2, h2⟩ := ih sound1 (hc.mono le1)
      (fun j hj => (ha j (.tail _ hj)).mono le1) (fun j hj => (hb j (.tail _ hj)).mono le1)
    refine ⟨vs2, le1.trans le2, sound2, places2.trans places1, fun k j hk => ?_⟩
    simp only [Paths.chooseAll, ready_eq]
    cases k with
    | zero =>
      cases Option.some.inj hk
      exact h1.mono le2
    | succ k => exact h2 k j hk

theorem Paths.chooseAll_length (c : Lit) (a b : Nat → Nat) (regs : List Nat) :
    (s.chooseAll c a b regs).1.length = regs.length := by
  induction regs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [Paths.chooseAll, ready_eq]
    exact congrArg (· + 1) ih

theorem Paths.parts_holds {l a b : Lit} (sound : s.Sound vs course) (h : s.parts l = some (a, b)) :
    (Fact.both a b l).Holds vs := by
  obtain ⟨d, hd, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · split at hf
    · rename_i same
      cases hf
      exact same ▸ sound.facts _ (Index.mem_of_mem_get hd)
    · cases hf
  · cases hf

/-- The new guard is true if one of the two is. If so, the literal chooses one that is true. -/
theorem Paths.either_holds {g h : Lit} {v w : Bool} (sound : s.Sound vs course) (hg : Settles vs g v)
    (hh : Settles vs h w) :
    ∃ vs', vs <+: vs' ∧ (s.either g h).2.2.Sound vs' course ∧ (s.either g h).2.2.places = s.places ∧
      Settles vs' (s.either g h).2.1 (v || w) ∧
      ∃ chosen, Settles vs' (s.either g h).1 chosen ∧ ((v || w) = true → (if chosen then v else w) = true) := by
  unfold Paths.either
  simp only
  split
  · rename_i c guard parted
    split at parted
    · rename_i a c0 a' c' hg0 hh0
      split at parted
      · rename_i same
        obtain ⟨rfl, rfl⟩ := same
        cases parted
        obtain ⟨u, chosen, ha, hc, hg'⟩ := parts_holds sound hg0
        obtain ⟨u', chosen', ha', hc', hh'⟩ := parts_holds sound hh0
        cases ha.unique ha'
        cases hc.flip.unique hc'
        cases hg.unique hg'
        cases hh.unique hh'
        refine ⟨vs, List.prefix_rfl, sound, rfl, ?_, chosen, hc, ?_⟩
        · cases chosen <;> simpa using ha
        · cases chosen <;> simp
      · cases parted
    · cases parted
  · obtain ⟨vs', le, sound', places, hn⟩ := both_holds sound hg.flip hh.flip
    refine ⟨vs', le, sound', places, by simpa using hn.flip, ?_⟩
    split
    · exact ⟨!w, hh.flip.mono le, by cases v <;> cases w <;> simp⟩
    · exact ⟨v, hg.mono le, by cases v <;> cases w <;> simp⟩

end Matchmark.Prove.Sat
