/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallEvent

/-!
# The two ways behind a branch

`fork` goes on along both ways behind a branch, one after the other. A way has a guard, a literal that is true in the
runs that take it, and a goal on this way only has to hold if the guard is true. If a plan says that no run takes a
way, `never` adds the goal that its guard is false instead.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-! ## Ways -/

/-- One way through both sides -/
structure Way where
  /-- true in the runs that take this way; none at the start, which all runs take -/
  guard : Option Lit := none
  /-- the conditions of the branches on the way -/
  known : List Lit := []

/-- Whether two literals are written the same -/
def Lit.beq (a b : Lit) : Bool := a.row.beq b.row && a.bit.beq b.bit && (bif a.value then b.value else !b.value)

/-- What is known of a condition on this way -/
def Way.says (w : Way) (l : Lit) : Option Bool :=
  bif w.known.any l.beq then some true else bif w.known.any l.flip.beq then some false else none

/-- The way on which this condition is true too -/
def Paths.narrow (s : Paths) (w : Way) (l : Lit) : Way × Paths :=
  match w.guard with
  | none => (⟨some l, l :: w.known⟩, s)
  | some g => match s.both g l with
    | (b, s) => (⟨some b, l :: w.known⟩, s)

/-- What a plan says about a branch: follow both ways, or only that on which its condition is true or false. -/
inductive Follow
  | both
  | yes
  | no
  deriving DecidableEq, Repr, Inhabited

/-- What a walk found -/
structure Walked where
  goals : List (Nat × Nat)
  rows : Paths
  /-- the rest of the plan -/
  plan : List Follow

/--
Adds goals that only have to hold if the guard is true. For a guard the goal is about a row that holds what the first
row holds if the guard is true, and otherwise what the second row holds.
-/
def Paths.under (s : Paths) (guard : Option Lit) : List (Nat × Nat) → List (Nat × Nat) →
    Option (List (Nat × Nat) × Paths)
  | [], goals => some (goals, s)
  | (x, y) :: rest, goals => Sat.ready x fun x => Sat.ready y fun y =>
    bif x.beq y then s.under guard rest goals
    else match guard with
      | none => s.under guard rest ((x, y) :: goals)
      | some g => bif x.blt s.next && y.blt s.next then
          match s.choose g x y with
          | (w, s) => Sat.ready w fun w => s.under guard rest ((w, y) :: goals)
        else none

/-- The goal that no run takes this way -/
def Paths.never (s : Paths) (way : Way) (goals : List (Nat × Nat)) (plan : List Follow) : Option Walked :=
  match s.number 1#32 with
  | (one, s) => match s.number 0#32 with
    | (nought, s) => (s.under way.guard [(one, nought)] goals).map fun (goals, s) => ⟨goals, s, plan⟩

/-- How a walk goes on, from two sides, a way, the goals so far and the rest of the plan -/
abbrev Rest := Two → Way → List (Nat × Nat) → List Follow → Option Walked

/-- One of the two ways behind a branch -/
def Two.side (t : Two) (way : Way) (l : Lit) (follow : Bool) (goals : List (Nat × Nat)) (plan : List Follow)
    (go : Rest) : Option Walked :=
  match t.rows.narrow way l with
  | (way, s) => bif follow then go { t with rows := s } way goals plan else s.never way goals plan

/-- Both ways behind a branch with this condition. The second one starts with the rows and the goals of the first. -/
def Two.fork (t : Two) (way : Way) (l : Lit) (goals : List (Nat × Nat)) (plan : List Follow) (go : Bool → Rest) :
    Option Walked :=
  let follow := plan.headD .both
  (t.side way l (match follow with | .no => false | _ => true) goals plan.tail (go true)).bind fun r =>
    { t with rows := r.rows }.side way l.flip (match follow with | .yes => false | _ => true) r.goals r.plan (go false)

/-! ## What is true of ways -/

variable {f : Function} {S T : Stack} {s₀ t₀ now wait : RV32.State} {vs vs' : List Word} {t : Two} {s : Paths}
  {way : Way} {l : Lit} {goals : List (Nat × Nat)} {plan : List Follow} {r : Walked}

/-- The guard is a literal of these rows. -/
def Way.Fits (way : Way) (vs : List Word) : Prop := ∀ g, way.guard = some g → ∃ b, Settles vs g b

/-- The run takes this way. -/
structure Way.Taken (way : Way) (vs : List Word) : Prop where
  guard : ∀ g, way.guard = some g → Settles vs g true
  known : ∀ l ∈ way.known, Settles vs l true

theorem Way.Taken.fits (taken : way.Taken vs) : way.Fits vs := fun g hg => ⟨true, taken.guard g hg⟩

theorem Way.Taken.mono (taken : way.Taken vs) (le : vs <+: vs') : way.Taken vs' :=
  ⟨fun g hg => (taken.guard g hg).mono le, fun l hl => (taken.known l hl).mono le⟩

theorem Lit.eq_of_beq {a b : Lit} (h : a.beq b = true) : a = b := by
  obtain ⟨row, bit, value⟩ := a
  obtain ⟨row', bit', value'⟩ := b
  simp only [Lit.beq, Bool.and_eq_true] at h
  cases Nat.eq_of_beq_eq_true h.1.1
  cases Nat.eq_of_beq_eq_true h.1.2
  cases value <;> cases value' <;> simp_all

theorem Way.says_holds {b v : Bool} (taken : way.Taken vs) (hl : Settles vs l v) (says : way.says l = some b) :
    v = b := by
  unfold Way.says at says
  cases yes : way.known.any l.beq with
  | true =>
    rw [yes] at says
    cases says
    obtain ⟨k, mem, same⟩ := List.any_eq_true.1 yes
    cases Lit.eq_of_beq same
    exact hl.unique (taken.known _ mem)
  | false =>
    rw [yes, Bool.cond_false] at says
    cases no : way.known.any l.flip.beq with
    | true =>
      rw [no] at says
      cases says
      obtain ⟨k, mem, same⟩ := List.any_eq_true.1 no
      cases Lit.eq_of_beq same
      simpa using hl.flip.unique (taken.known _ mem)
    | false => rw [no] at says; cases says

theorem Paths.narrow_holds {b : Bool} (sound : s.Sound vs anywhere) (fits : way.Fits vs) (hl : Settles vs l b) :
    ∃ vs', vs <+: vs' ∧ (s.narrow way l).2.Sound vs' anywhere ∧ (s.narrow way l).1.Fits vs' ∧
      (way.Taken vs → b = true → (s.narrow way l).1.Taken vs') := by
  unfold Paths.narrow
  cases hg : way.guard with
  | none =>
    refine ⟨vs, List.prefix_rfl, sound, fun g h => ?_, fun taken yes => ⟨fun g h => ?_, fun k hk => ?_⟩⟩
    · cases h; exact ⟨b, hl⟩
    · cases h; exact yes ▸ hl
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact yes ▸ hl
      · exact taken.known k hk
  | some g =>
    obtain ⟨v, hv⟩ := fits g hg
    obtain ⟨vs', le, sound', _, both⟩ := Paths.both_holds sound hv hl
    refine ⟨vs', le, sound', fun g h => ?_, fun taken yes => ⟨fun g' h => ?_, fun k hk => ?_⟩⟩
    · cases h; exact ⟨_, both⟩
    · cases h
      cases hv.unique (taken.guard g hg)
      cases yes
      exact both
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact (yes ▸ hl).mono le
      · exact (taken.known k hk).mono le

theorem Met.of_mono (met : Met goals vs') (le : vs <+: vs') : Met goals vs :=
  fun g hg _ _ hv hv' => met g hg _ _ (hv.mono le) (hv'.mono le)

/-- The rows for guarded goals fit, and in a run that takes the way these goals say the same as the plain ones. -/
theorem Paths.under_holds {guard : Option Lit} {new all : List (Nat × Nat)} {s' : Paths} (sound : s.Sound vs anywhere)
    (fits : ∀ g, guard = some g → ∃ b, Settles vs g b) (run : s.under guard new goals = some (all, s')) :
    (∀ g ∈ goals, g ∈ all) ∧ ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere ∧
      ((∀ g, guard = some g → Settles vs g true) → ∀ vs'', vs' <+: vs'' → Met all vs'' → Met new vs'') := by
  induction new generalizing s vs goals with
  | nil => cases run; exact ⟨fun _ h => h, vs, List.prefix_rfl, sound, fun _ _ _ _ _ h => nomatch h⟩
  | cons pair rest ih =>
    obtain ⟨x, y⟩ := pair
    rw [Paths.under, Sat.ready_eq, Sat.ready_eq] at run
    cases same : x.beq y with
    | true =>
      rw [same, Bool.cond_true] at run
      cases Nat.eq_of_beq_eq_true same
      obtain ⟨old, vs', le, sound', met⟩ := ih sound fits run
      refine ⟨old, vs', le, sound', fun yes vs'' le' h g hg v v' hv hv' => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hv.unique hv'
      · exact met yes vs'' le' h g hg v v' hv hv'
    | false =>
      rw [same, Bool.cond_false] at run
      cases guard with
      | none =>
        obtain ⟨old, vs', le, sound', met⟩ := ih sound fits run
        refine ⟨fun g hg => old g (.tail _ hg), vs', le, sound', fun yes vs'' le' h g hg => ?_⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact h _ (old _ (.head _))
        · exact met yes vs'' le' h g hg
      | some g =>
        dsimp only at run
        obtain ⟨small, run⟩ := of_bif run
        rw [Sat.ready_eq] at run
        simp only [Bool.and_eq_true, Nat.blt_eq, sound.next] at small
        obtain ⟨b, hb⟩ := fits g rfl
        have row {x : Nat} (hx : x < vs.length) : Puts vs x (vs.getD x 0#32) := fun rows hr => hr x hx
        obtain ⟨vs1, le1, sound1, _, hw⟩ := Paths.choose_holds sound hb (row small.1) (row small.2)
        obtain ⟨old, vs', le, sound', met⟩ := ih sound1 (fun g' h => by cases h; exact ⟨b, hb.mono le1⟩) run
        refine ⟨fun g hg => old g (.tail _ hg), vs', le1.trans le, sound', fun yes vs'' le' h g' hg => ?_⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · intro v v' hv hv'
          cases hb.unique (yes g rfl)
          have := h _ (old _ (.head _)) _ v' (hw.mono (le.trans le')) hv'
          rw [ite_eq_left rfl] at this
          exact (hv.unique ((row small.1).mono ((le1.trans le).trans le'))).trans this
        · exact met (fun g' h => by cases h; exact (yes g rfl).mono le1) vs'' le' h g' hg

/-- The goals of a walk are kept, and its rows can be filled from these. -/
def Walked.Keeps (r : Walked) (goals : List (Nat × Nat)) (vs : List Word) : Prop :=
  (∀ g ∈ goals, g ∈ r.goals) ∧ ∃ vs', vs <+: vs' ∧ r.rows.Sound vs' anywhere

/-- The goals hold in all rows that fit the walk and start like these. -/
def Walked.Shown (r : Walked) (vs : List Word) : Prop :=
  ∀ vs', vs <+: vs' → r.rows.Sound vs' anywhere → Met r.goals vs'

theorem Walked.Shown.mono (shown : r.Shown vs) (le : vs <+: vs') : r.Shown vs' :=
  fun _ le' sound => shown _ (le.trans le') sound

theorem Walked.Keeps.of_mono (keeps : r.Keeps goals vs') (le : vs <+: vs') : r.Keeps goals vs :=
  ⟨keeps.1, let ⟨vs'', le', sound⟩ := keeps.2; ⟨vs'', le.trans le', sound⟩⟩

theorem Paths.never_keeps (sound : s.Sound vs anywhere) (fits : way.Fits vs) (run : s.never way goals plan = some r) :
    r.Keeps goals vs := by
  obtain ⟨vs1, le1, sound1, _, _⟩ := Paths.number_holds sound 1#32
  obtain ⟨vs2, le2, sound2, _, _⟩ := Paths.number_holds sound1 0#32
  obtain ⟨⟨all, s'⟩, did, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  obtain ⟨old, vs', le, sound', _⟩ := Paths.under_holds sound2 (fun g hg =>
    let ⟨b, hb⟩ := fits g hg; ⟨b, hb.mono (le1.trans le2)⟩) did
  exact ⟨old, vs', (le1.trans le2).trans le, sound'⟩

/-- No run takes a way for which `never` was shown. -/
theorem Paths.never_taken (sound : s.Sound vs anywhere) (taken : way.Taken vs)
    (run : s.never way goals plan = some r) (shown : r.Shown vs) : False := by
  obtain ⟨vs1, le1, sound1, _, one⟩ := Paths.number_holds sound 1#32
  obtain ⟨vs2, le2, sound2, _, nought⟩ := Paths.number_holds sound1 0#32
  obtain ⟨⟨all, s'⟩, did, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  have taken := taken.mono (le1.trans le2)
  obtain ⟨_, vs', le, sound', met⟩ := Paths.under_holds sound2 taken.fits did
  have := met taken.guard vs' List.prefix_rfl (shown vs' ((le1.trans le2).trans le) sound') _ (.head _) _ _
    (one.mono (le2.trans le)) (nought.mono le)
  exact absurd this (by decide)

theorem Two.Filled.rows_mono (filled : t.Filled vs) (le : vs <+: vs') (sound : s.Sound vs' anywhere) :
    ({ t with rows := s } : Two).Filled vs' :=
  ⟨sound, let ⟨r, val, h⟩ := filled.own; ⟨r, val, h.mono le⟩, let ⟨r, val, h⟩ := filled.other; ⟨r, val, h.mono le⟩⟩

theorem Two.Between.rows_mono (between : t.Between f S T s₀ t₀ vs now wait) (le : vs <+: vs')
    (sound : s.Sound vs' anywhere) : ({ t with rows := s } : Two).Between f S T s₀ t₀ vs' now wait :=
  ⟨⟨sound, between.holds.own.mono le, between.holds.other.mono le, between.holds.same, between.holds.tied⟩,
    between.savedLeft, between.savedRight⟩

/-- However a walk goes on, it keeps the goals, and its rows can be filled. -/
def Rest.Keeps (go : Rest) : Prop := ∀ {t : Two} {way : Way} {goals : List (Nat × Nat)} {plan : List Follow}
  {r : Walked} {vs : List Word}, t.Filled vs → way.Fits vs → go t way goals plan = some r → r.Keeps goals vs

/-- If a walk goes on from here like this and its goals are shown, this is true. -/
def Rest.Shows (go : Rest) (f : Function) (S T : Stack) (s₀ t₀ now wait : RV32.State) (vs : List Word) (claim : Prop) :
    Prop := ∀ {t : Two} {way : Way} {goals : List (Nat × Nat)} {plan : List Follow} {r : Walked} {vs' : List Word},
  vs <+: vs' → t.Between f S T s₀ t₀ vs' now wait → way.Taken vs' → go t way goals plan = some r → r.Shown vs' → claim

theorem Two.side_keeps {go : Rest} {b follow : Bool} (keeps : go.Keeps) (filled : t.Filled vs) (fits : way.Fits vs)
    (hl : Settles vs l b) (run : t.side way l follow goals plan go = some r) : r.Keeps goals vs := by
  obtain ⟨vs', le, sound, fits', _⟩ := Paths.narrow_holds filled.rows fits hl
  cases follow with
  | true => exact (keeps (filled.rows_mono le sound) fits' run).of_mono le
  | false => exact (Paths.never_keeps sound fits' run).of_mono le

theorem Two.side_shows {go : Rest} {follow : Bool} {claim : Prop} (between : t.Between f S T s₀ t₀ vs now wait)
    (taken : way.Taken vs) (hl : Settles vs l true) (run : t.side way l follow goals plan go = some r)
    (shown : r.Shown vs) (shows : go.Shows f S T s₀ t₀ now wait vs claim) : claim := by
  obtain ⟨vs', le, sound, _, taken'⟩ := Paths.narrow_holds between.holds.rows taken.fits hl
  cases follow with
  | true => exact shows le (between.rows_mono le sound) (taken' taken rfl) run (shown.mono le)
  | false => exact (Paths.never_taken sound (taken' taken rfl) run (shown.mono le)).elim

theorem Two.fork_keeps {go : Bool → Rest} {b : Bool} (keeps : ∀ taken, (go taken).Keeps) (filled : t.Filled vs)
    (fits : way.Fits vs) (hl : Settles vs l b) (run : t.fork way l goals plan go = some r) : r.Keeps goals vs := by
  obtain ⟨r1, run1, run2⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨old1, vs1, le1, sound1⟩ := side_keeps (keeps true) filled fits hl run1
  obtain ⟨old2, rest⟩ := side_keeps (keeps false) (filled.rows_mono le1 sound1)
    (fun g hg => let ⟨b, hb⟩ := fits g hg; ⟨b, hb.mono le1⟩) (hl.mono le1).flip run2
  exact Walked.Keeps.of_mono ⟨fun g hg => old2 g (old1 g hg), rest⟩ le1

/-- A run takes one of the two ways. -/
theorem Two.fork_shows {go : Bool → Rest} {b : Bool} {claim : Prop} (keeps : ∀ taken, (go taken).Keeps)
    (between : t.Between f S T s₀ t₀ vs now wait) (taken : way.Taken vs) (hl : Settles vs l b)
    (run : t.fork way l goals plan go = some r) (shown : r.Shown vs)
    (shows : (go b).Shows f S T s₀ t₀ now wait vs claim) : claim := by
  obtain ⟨r1, run1, run2⟩ := Option.bind_eq_some_iff.1 run
  have filled := between.holds.filled
  have fits {vs' : List Word} (le : vs <+: vs') : way.Fits vs' := (taken.mono le).fits
  cases b with
  | true =>
    refine side_shows between taken hl run1 (fun vs1 le1 sound1 => ?_) shows
    obtain ⟨old, vs2, le2, sound2⟩ := side_keeps (keeps false) (filled.rows_mono le1 sound1) (fits le1)
      (hl.mono le1).flip run2
    exact Met.of_mono (fun g hg => shown vs2 (le1.trans le2) sound2 g (old g hg)) le2
  | false =>
    obtain ⟨_, vs1, le1, sound1⟩ := side_keeps (keeps true) filled taken.fits hl run1
    exact side_shows (between.rows_mono le1 sound1) (taken.mono le1) (hl.mono le1).flip run2 (shown.mono le1)
      fun le => shows (le1.trans le)

end Matchmark.Prove.Sat
