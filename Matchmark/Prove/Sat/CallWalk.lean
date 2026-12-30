/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallWays

/-!
# Both sides, along all their ways

`walk` follows both sides of a claim from one call to the next and collects goals: pairs of rows that have to hold the
same. At a call these are the registers and the memory that the function can see, at the end what the caller can see.

At a branch that can go either way the walk goes on along both ways, one after the other. A way has a guard, a literal
that is true in the runs that take it, and a goal on this way only has to hold if the guard is true. What the solver has
to show at a way that no run takes is that its guard is false. A plan names such ways, so the walk does not follow
them. The plan needs no proof: a wrong one leads to a goal that does not hold.

All goals go into one problem for the solver. The rows that later calls and other ways add say nothing about earlier
rows, so what contradicts a goal that fails also does so without them.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-- Goes on behind the branch at this address, which the rows do not decide. -/
def Two.branch (code : List Piece) (named : List (Word × Function)) (t : Two) (pc : Word) (back : List Word)
    (way : Way) (goals : List (Nat × Nat)) (plan : List Follow) (go : Where → Rest) : Option Walked :=
  (fetch code pc).bind fun i =>
  match callOffset i, i.decode with
  | none, some (.branch c a b offset) => (t.rows.condition t.own.place c a b).bind fun (l, s) =>
    let to (taken : Bool) := Where.goTo named (bif taken then pc + offset else pc + .ofNat 32 i.size) back
    match way.says l with
    | some taken => go (to taken) { t with rows := s } way goals plan
    | none => { t with rows := s }.fork way l goals plan fun taken => go (to taken)
  | _, _ => none

/-- Both sides at a call or at the end. If they are not at the same one, no run may take this way. -/
def Two.event (c : Calls.Claim) (t : Two) (way : Way) (goals : List (Nat × Nat)) (plan : List Follow)
    (go : Where → Where → Rest) : Where → Where → Option Walked
  | .exit z, .exit z' => (t.needs c.function (finals c.function)).bind fun bytes =>
    (t.rows.under way.guard (bytes ++ t.returned c.function z z') goals).map fun (goals, s) => ⟨goals, s, plan⟩
  | .call g back, .call g' back' =>
    if g = g' then
      (t.demand c.function g.assume).bind fun (conditions, t) =>
      (t.call c.function g).bind fun (bytes, after) =>
      (after.rows.under way.guard (bytes ++ (conditions ++ t.asked g)) goals).bind fun (goals, s) =>
        bif g.returns then
          (Where.comeBack (c.calls.map fun f => (f.left, f)) t.rows (t.own.row 1) back).bind fun p =>
          (Where.comeBack (c.calls.map fun f => (f.right, f)) t.rows (t.other.row 1) back').bind fun q =>
            go p q { after with rows := s } way goals plan
        else some ⟨goals, s, plan⟩
    else t.rows.never way goals plan
  | _, _ => t.rows.never way goals plan

/--
Follows one side for at most `n` instructions, up to its next call, its end or the next branch that the rows do not
decide. Then the walk goes on with `on` behind the branch, and otherwise with `stop`.
-/
def Two.leg (f : Function) (code : List Piece) (named : List (Word × Function)) (n : Nat) (p : Where)
    (on stop : Where → Rest) : Rest := fun t way goals plan =>
  (t.run f code named n p).bind fun (p, t) =>
  match p with
  | .at pc back => t.rows.ready fun s => { t with rows := s }.branch code named pc back way goals plan on
  | p => stop p t way goals plan

/--
Follows both sides for so many branches and calls, with at most `n` instructions between two of them. First the left
side goes on up to its next call or its end, and then the right one. The side that goes on is the first one of the two.
-/
def walk (c : Calls.Claim) (n : Nat) : Nat → Bool → Where → Where → Rest
  | 0, _, _, _ => fun _ _ _ _ => none
  | events + 1, false, p, q =>
    Two.leg c.function c.left (c.calls.map fun f => (f.left, f)) n p (fun p => walk c n events false p q)
      fun p t => walk c n events true q p t.swap
  | events + 1, true, q, p =>
    Two.leg c.function c.right (c.calls.map fun f => (f.right, f)) n q (fun q => walk c n events true q p)
      fun q t way goals plan => t.swap.event c way goals plan (walk c n events false) p q

/-! ## What is true of a walk -/

variable {f : Function} {S T : Stack} {s₀ t₀ now wait : RV32.State} {vs vs' : List Word} {t t' : Two}
  {way : Way} {goals : List (Nat × Nat)} {plan : List Follow} {r : Walked}

theorem Where.Stands.state {w : Where} {p : Point} (stands : w.Stands vs now p) : p.state = now := by
  cases stands <;> rfl

theorem Where.Stands.mono {w : Where} {p : Point} (stands : w.Stands vs now p) (le : vs <+: vs') :
    w.Stands vs' now p :=
  match stands with
  | .at => .at
  | .call => .call
  | .exit hz => .exit (hz.mono le)

theorem Two.Between.swap (between : t.Between f S T s₀ t₀ vs now wait) : t.swap.Between f T S t₀ s₀ vs wait now :=
  ⟨between.holds.swap, between.savedRight, between.savedLeft⟩

/-- On the way, the code of a side changes no byte outside of the memory that it may use. -/
theorem Arrives.mem {side : Side} {p x : Point} (gets : Arrives side p x) (well : x ≠ .stuck) {a : Word}
    (out : ∀ g ∈ side.memory, g.writable = true → ¬ g.Has a 1) : x.state.mem a = p.state.mem a := by
  induction gets with
  | here => rfl
  | @next pc back s _ rest ih =>
    rcases Side.next_mem side pc back s out with stuck | same
    · rw [stuck] at rest
      cases rest
      exact absurd rfl well
    · exact (ih well).trans same

/-- One side goes on up to its next call, its end, or a branch that the rows do not decide. -/
theorem Two.run_between {side : Side} {n : Nat} {w w' : Where} {p : Point}
    (memory : side.memory = f.regions s₀.regs) (ready : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (between : t.Between f S T s₀ t₀ vs now wait) (stands : w.Stands vs now p)
    (run : t.run f side.code side.named n w = some (w', t')) :
    ∃ vs' now' x, vs <+: vs' ∧ t'.Between f S T s₀ t₀ vs' now' wait ∧ w'.Stands vs' now' x ∧ Arrives side p x := by
  obtain ⟨vs', now', x, le, holds, stands', gets⟩ := run_holds memory ready right between.holds stands run
  refine ⟨vs', now', x, le, ⟨holds, fun a has free only => ?_, between.savedRight⟩, stands', gets⟩
  rw [← stands'.state, gets.mem (by cases stands' <;> exact nofun) fun g hg writes => ?_, stands.state]
  · exact between.savedLeft a has free only
  · have room := ready.room
    rw [memory] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · intro inside
      refine free ⟨has.1, ?_⟩
      have inside : (a - (read s₀.regs 2#5 - .ofNat 32 f.stack)).toNat + 1 ≤ f.stack := inside
      have : (read s₀.regs 2#5).toNat < 2 ^ 32 := (read s₀.regs 2#5).isLt
      have := a.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at inside
      have := has.1
      omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      intro inside
      simp [Memory.region, only p hp inside] at writes

/-- What `branch` found: the instruction, and the condition with its rows. -/
theorem Two.branch_eq {code : List Piece} {named : List (Word × Function)} {pc : Word} {back : List Word}
    {go : Where → Rest} (run : t.branch code named pc back way goals plan go = some r) :
    ∃ i c a b offset l s, fetch code pc = some i ∧ callOffset i = none ∧ i.decode = some (.branch c a b offset) ∧
      t.rows.condition t.own.place c a b = some (l, s) ∧
      let to (taken : Bool) := Where.goTo named (bif taken then pc + offset else pc + .ofNat 32 i.size) back
      match way.says l with
      | some taken => go (to taken) { t with rows := s } way goals plan = some r
      | none => { t with rows := s }.fork way l goals plan (fun taken => go (to taken)) = some r := by
  obtain ⟨i, fetched, run⟩ := Option.bind_eq_some_iff.1 run
  split at run
  · rename_i c a b offset jumps decoded
    obtain ⟨⟨l, s⟩, condition, run⟩ := Option.bind_eq_some_iff.1 run
    refine ⟨i, c, a, b, offset, l, s, fetched, jumps, decoded, condition, ?_⟩
    dsimp only at run ⊢
    split at run <;> exact run
  · cases run

theorem Two.branch_keeps {code : List Piece} {named : List (Word × Function)} {pc : Word} {back : List Word}
    {go : Where → Rest} (keeps : ∀ w, (go w).Keeps) (filled : t.Filled vs) (fits : way.Fits vs)
    (run : t.branch code named pc back way goals plan go = some r) : r.Keeps goals vs := by
  obtain ⟨i, c, a, b, offset, l, s, _, _, _, condition, run⟩ := branch_eq run
  obtain ⟨regs, val, own⟩ := filled.own
  obtain ⟨vs1, le1, sound1, _, hl⟩ := Paths.condition_holds filled.rows (own.place fun _ => 0#8) condition
  have filled := filled.rows_mono le1 sound1
  have fits : way.Fits vs1 := fun g hg => let ⟨b, hb⟩ := fits g hg; ⟨b, hb.mono le1⟩
  refine Walked.Keeps.of_mono ?_ le1
  dsimp only at run
  split at run
  · exact keeps _ filled fits run
  · exact fork_keeps (fun _ => keeps _) filled fits hl run

theorem Two.branch_shows {side : Side} {pc : Word} {back : List Word} {go : Where → Rest} {claim : Prop}
    (keeps : ∀ w, (go w).Keeps) (between : t.Between f S T s₀ t₀ vs now wait) (taken : way.Taken vs)
    (run : t.branch side.code side.named pc back way goals plan go = some r) (shown : r.Shown vs)
    (shows : ∀ {w : Where} {vs' : List Word}, vs <+: vs' → w.Stands vs' now (side.next pc back now) →
      (go w).Shows f S T s₀ t₀ now wait vs' claim) : claim := by
  obtain ⟨i, c, a, b, offset, l, s, fetched, jumps, decoded, condition, run⟩ := branch_eq run
  obtain ⟨vs1, le1, sound1, _, hl⟩ :=
    Paths.condition_holds between.holds.rows (between.holds.own.holds.place now.mem) condition
  have between := between.rows_mono le1 sound1
  have taken := taken.mono le1
  have stands : (Where.goTo side.named (bif c.eval (read now.regs a) (read now.regs b) then pc + offset
      else pc + .ofNat 32 i.size) back).Stands vs1 now (side.next pc back now) := by
    unfold Side.next
    rw [fetched]
    dsimp only
    rw [jumps, decoded]
    dsimp only
    cases c.eval (read now.regs a) (read now.regs b) <;> exact Where.goTo_stands side ..
  dsimp only at run
  split at run
  · rename_i says
    rw [Way.says_holds taken hl says] at stands
    exact shows le1 stands List.prefix_rfl between taken run (shown.mono le1)
  · exact fork_shows (fun _ => keeps _) between taken hl run (shown.mono le1) (shows le1 stands)

theorem Two.leg_keeps {code : List Piece} {named : List (Word × Function)} {n : Nat} {p : Where}
    {on stop : Where → Rest} (keepsOn : ∀ w, (on w).Keeps) (keepsStop : ∀ w, (stop w).Keeps) :
    (Two.leg f code named n p on stop).Keeps := by
  intro t way goals plan r vs filled fits run
  obtain ⟨⟨p1, t1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨vs1, le1, filled1⟩ := Two.run_filled filled run1
  have fits : way.Fits vs1 := fun g hg => let ⟨b, hb⟩ := fits g hg; ⟨b, hb.mono le1⟩
  refine Walked.Keeps.of_mono ?_ le1
  cases p1 with
  | «at» pc back =>
    dsimp only at run
    rw [Paths.ready_eq] at run
    exact branch_keeps keepsOn filled1 fits run
  | call | exit => exact keepsStop _ filled1 fits run

theorem Two.leg_shows {side : Side} {n : Nat} {p : Where} {P : Point} {on stop : Where → Rest} {claim : Point → Prop}
    (memory : side.memory = f.regions s₀.regs) (ready : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (before : ∀ {P x : Point}, Arrives side P x → claim x → claim P) (keepsOn : ∀ w, (on w).Keeps)
    (stands : p.Stands vs now P)
    (showsOn : ∀ {w x now vs'}, vs <+: vs' → w.Stands vs' now x → (on w).Shows f S T s₀ t₀ now wait vs' (claim x))
    (showsStop : ∀ {w x now vs'}, vs <+: vs' → w.Stands vs' now x →
      (stop w).Shows f S T s₀ t₀ now wait vs' (claim x)) :
    (Two.leg f side.code side.named n p on stop).Shows f S T s₀ t₀ now wait vs (claim P) := by
  intro t way goals plan r vs0 le0 between taken run shown
  obtain ⟨⟨p1, t1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨vs1, now1, x, le1, between1, stands1, gets⟩ :=
    Two.run_between memory ready right between (stands.mono le0) run1
  refine before gets ?_
  have taken := taken.mono le1
  have shown := shown.mono le1
  cases p1 with
  | «at» pc back =>
    dsimp only at run
    rw [Paths.ready_eq] at run
    cases stands1 with
    | «at» =>
    refine before (.next .here) (branch_shows (side := side) keepsOn between1 taken run shown fun le stands => ?_)
    exact showsOn ((le0.trans le1).trans le) stands
  | call | exit => exact showsStop (le0.trans le1) stands1 List.prefix_rfl between1 taken run shown

theorem Two.event_keeps {c : Calls.Claim} {p q : Where} {go : Where → Where → Rest} (keeps : ∀ p q, (go p q).Keeps)
    (filled : t.Filled vs) (fits : way.Fits vs) (run : t.event c way goals plan go p q = some r) :
    r.Keeps goals vs := by
  have never (run : t.rows.never way goals plan = some r) := Paths.never_keeps filled.rows fits run
  rcases p with _ | ⟨g, back⟩ | z <;> rcases q with _ | ⟨g', back'⟩ | z' <;> try (exact never run)
  · dsimp only [event] at run
    split at run
    · obtain ⟨⟨asked, t3⟩, run3, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨vs1, le1, filled1⟩ := Two.demand_filled filled run3
      obtain ⟨⟨bytes, after⟩, called, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨vs2, le2, filled2⟩ := Two.call_filled filled1 called
      obtain ⟨⟨all, s⟩, guarded, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨old, vs3, le3, sound3, _⟩ := Paths.under_holds filled2.rows (fun g hg =>
        let ⟨b, hb⟩ := fits g hg; ⟨b, hb.mono (le1.trans le2)⟩) guarded
      have le := (le1.trans le2).trans le3
      cases returns : g.returns with
      | false =>
        rw [returns] at run
        cases run
        exact ⟨old, vs3, le, sound3⟩
      | true =>
        rw [returns] at run
        obtain ⟨p3, _, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨q3, _, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨keep, rest⟩ := keeps p3 q3 (filled2.rows_mono le3 sound3) (fun g hg =>
          let ⟨b, hb⟩ := fits g hg; ⟨b, hb.mono le⟩) run
        exact Walked.Keeps.of_mono ⟨fun g hg => keep g (old g hg), rest⟩ le
    · exact never run
  · obtain ⟨bytes, _, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨⟨all, s⟩, guarded, same⟩ := Option.map_eq_some_iff.1 run
    cases same
    obtain ⟨old, vs1, le1, sound1, _⟩ := Paths.under_holds filled.rows fits guarded
    exact ⟨old, vs1, le1, sound1⟩

/-- If the goals from here on are shown, the two sides do the same from here on. -/
theorem Two.event_shows {c : Calls.Claim} {p q : Where} {P Q : Point} {go : Where → Where → Rest}
    (alike : c.function.Alike S T s₀ t₀) (known : Shared c.function s₀.regs t₀.regs) (keeps : ∀ p q, (go p q).Keeps)
    (between : t.Between c.function S T s₀ t₀ vs now wait) (taken : way.Taken vs)
    (standsLeft : p.Stands vs now P) (standsRight : q.Stands vs wait Q)
    (run : t.event c way goals plan go p q = some r) (shown : r.Shown vs)
    (shows : ∀ {p q P Q now wait vs}, p.Stands vs now P → q.Stands vs wait Q →
      (go p q).Shows c.function S T s₀ t₀ now wait vs (c.Same S T s₀ t₀ P Q)) : c.Same S T s₀ t₀ P Q := by
  have left := alike.left
  have right := alike.right
  have never (run : t.rows.never way goals plan = some r) : c.Same S T s₀ t₀ P Q :=
    (Paths.never_taken between.holds.rows taken run shown).elim
  rcases p with _ | ⟨g, back⟩ | z <;> rcases q with _ | ⟨g', back'⟩ | z' <;> try (exact never run)
  · dsimp only [event] at run
    split at run
    · rename_i same
      cases same
      obtain ⟨⟨asked, t3⟩, run3, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨vs1, le1, both, conditions⟩ := Two.demand_holds alike between run3
      obtain ⟨⟨bytes, after⟩, called, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨⟨all, s⟩, guarded, run⟩ := Option.bind_eq_some_iff.1 run
      have goesOn (h : g.returns = true) : ∃ p3 q3,
          Where.comeBack (c.calls.map fun f => (f.left, f)) t3.rows (t3.own.row 1) back = some p3 ∧
          Where.comeBack (c.calls.map fun f => (f.right, f)) t3.rows (t3.other.row 1) back' = some q3 ∧
          go p3 q3 { after with rows := s } way all plan = some r := by
        rw [h] at run
        obtain ⟨p3, hp, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨q3, hq, run⟩ := Option.bind_eq_some_iff.1 run
        exact ⟨p3, q3, hp, hq, run⟩
      have met2 : Met (bytes ++ (asked ++ t3.asked g)) vs1 := by
        obtain ⟨vs2, le2, filled2⟩ := Two.call_filled both.holds.filled called
        have taken := taken.mono (le1.trans le2)
        obtain ⟨_, vs3, le3, sound3, met⟩ := Paths.under_holds filled2.rows taken.fits guarded
        have le := (le1.trans le2).trans le3
        have ⟨last, vs4, le4, sound4⟩ : r.Keeps all vs3 := by
          cases returns : g.returns with
          | false =>
            rw [returns] at run
            cases run
            exact ⟨fun _ h => h, vs3, List.prefix_rfl, sound3⟩
          | true =>
            obtain ⟨p3, q3, _, _, run⟩ := goesOn returns
            exact keeps p3 q3 (filled2.rows_mono le3 sound3) (taken.mono le3).fits run
        exact (met taken.guard vs4 le4 fun g hg => shown vs4 (le.trans le4) sound4 g (last g hg)).of_mono
          ((le2.trans le3).trans le4)
      have conditions := conditions fun g hg => met2 g (List.mem_append_right _ (List.mem_append_left _ hg))
      obtain ⟨same, rest⟩ := Two.call_holds alike known both
        (fun g hg => met2 g (List.mem_append_right _ (List.mem_append_right _ hg)))
        (fun g hg => met2 g (List.mem_append_left _ hg)) conditions.1 conditions.2 called
      cases standsLeft with
      | call =>
      cases standsRight with
      | call =>
      refine .call .call .call same fun returns s' t' answers => ?_
      obtain ⟨p3, q3, hp, hq, run⟩ := goesOn returns
      obtain ⟨vs4, le4, between4⟩ := rest s' t' answers
      have taken := taken.mono (le1.trans le4)
      obtain ⟨_, vs5, le5, sound5, _⟩ := Paths.under_holds between4.holds.rows taken.fits guarded
      have standsp := Where.comeBack_stands (side := c.leftSide s₀.regs) (now := s') both.holds.rows
        (both.holds.own.holds.reg 1#5) hp
      have standsq := Where.comeBack_stands (side := c.rightSide t₀.regs) (now := t') both.holds.rows
        (both.holds.other.holds.reg 1#5) hq
      exact shows standsp standsq (le4.trans le5) (between4.rows_mono le5 sound5) (taken.mono le5) run
        (shown.mono ((le1.trans le4).trans le5))
    · exact never run
  · obtain ⟨bytes, needs, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨⟨all, s⟩, guarded, same⟩ := Option.map_eq_some_iff.1 run
    cases same
    have met : Met (bytes ++ t.returned c.function z z') vs := by
      obtain ⟨_, vs1, le1, sound1, met⟩ := Paths.under_holds between.holds.rows taken.fits guarded
      exact (met taken.guard vs1 List.prefix_rfl (shown vs1 le1 sound1)).of_mono le1
    cases standsLeft with
    | exit hz =>
    cases standsRight with
    | exit hz' =>
    have mem {i : Reg} (hi : i ∈ kept) (out : i ∉ c.function.results) :
        i ∈ kept.filter fun i => !isIn i c.function.results := by
      refine List.mem_filter.2 ⟨hi, ?_⟩
      cases h : isIn i c.function.results
      · rfl
      · exact absurd (isIn_iff.1 h) out
    have keepsLeft (i : Reg) (hi : i ∈ kept) (out : i ∉ c.function.results) : read now.regs i = read s₀.regs i :=
      met (_, _) (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, mem hi out, .head _⟩)))
        _ _ (between.holds.own.holds.reg i) (between.holds.own.start i)
    have keepsRight (i : Reg) (hi : i ∈ kept) (out : i ∉ c.function.results) : read wait.regs i = read t₀.regs i :=
      met (_, _) (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, mem hi out, .tail _ (.head _)⟩)))
        _ _ (between.holds.other.holds.reg i) (between.holds.other.start i)
    obtain ⟨finals, outside⟩ := Two.needs_holds left right known between.holds (fun tie mem => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
      exact ⟨.inr ⟨p, (List.mem_filter.1 hp).1, inPart_keyOf p⟩, .inr ⟨p, (List.mem_filter.1 hp).1, inPart_keyOf p⟩⟩)
      needs fun g hg => met g (List.mem_append_left _ hg)
    refine .exit .exit .exit ?_ ?_ ⟨⟨keepsLeft, between.savedLeft⟩, ⟨keepsRight, between.savedRight⟩,
      fun i hi => ?_, fun a b hab => ?_⟩
    · exact congrArg (· &&& _) (met (_, _) (List.mem_append_right _ (.head _)) _ _ hz (between.holds.own.start 1#5))
    · exact congrArg (· &&& _)
        (met (_, _) (List.mem_append_right _ (.tail _ (.head _))) _ _ hz' (between.holds.other.start 1#5))
    · exact met (_, _) (List.mem_append_right _
        (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))))) _ _
        (between.holds.own.holds.reg i) (between.holds.other.holds.reg i)
    · cases hab with
      | part hp hn =>
        have := finals _ (List.mem_map.2 ⟨_, hp, rfl⟩) _ hn
        rwa [keyAddress_keyOf, keyAddress_keyOf] at this
      | outside l r => exact outside _ l r

/-- What both sides do from later points on, they do from earlier ones on too. -/
theorem _root_.Matchmark.Calls.Claim.Same.before {c : Calls.Claim} {P Q x y : Point} (same : c.Same S T s₀ t₀ x y)
    (left : Arrives (c.leftSide s₀.regs) P x) (right : Arrives (c.rightSide t₀.regs) Q y) :
    c.Same S T s₀ t₀ P Q := by
  cases same with
  | exit stops stops' to to' answers => exact .exit (left.stops stops) (right.stops stops') to to' answers
  | call stops stops' alike rest => exact .call (left.stops stops) (right.stops stops') alike rest

/-- The goals of a walk are kept, and its rows can be filled from any rows that fit its beginning. -/
theorem walk_keeps {c : Calls.Claim} {n events : Nat} {right : Bool} {p q : Where} :
    (walk c n events right p q).Keeps := by
  induction events generalizing right p q with
  | zero => intro _ _ _ _ _ _ _ _ run; cases run
  | succ events ih =>
    cases right with
    | false => exact Two.leg_keeps (fun _ => ih) fun _ _ _ _ _ _ _ filled => ih filled.swap
    | true => exact Two.leg_keeps (fun _ => ih) fun _ _ _ _ _ _ _ filled => Two.event_keeps (fun _ _ => ih) filled.swap

/-- If the goals of a walk are shown, the two sides do the same. -/
theorem walk_shows {c : Calls.Claim} {n events : Nat} (alike : c.function.Alike S T s₀ t₀)
    (known : Shared c.function s₀.regs t₀.regs) {p q : Where} {P Q : Point}
    (standsLeft : p.Stands vs now P) (standsRight : q.Stands vs wait Q) :
    (walk c n events false p q).Shows c.function S T s₀ t₀ now wait vs (c.Same S T s₀ t₀ P Q) ∧
      (walk c n events true q p).Shows c.function T S t₀ s₀ wait now vs (c.Same S T s₀ t₀ P Q) := by
  induction events generalizing p q P Q now wait vs with
  | zero => exact ⟨fun _ _ _ run => (nomatch run), fun _ _ _ run => (nomatch run)⟩
  | succ events ih =>
    constructor
    · exact Two.leg_shows (side := c.leftSide s₀.regs) (claim := fun P => c.Same S T s₀ t₀ P Q) rfl alike.left
        alike.right (fun gets same => same.before gets .here) (fun _ => walk_keeps) standsLeft
        (fun le stands => (ih stands (standsRight.mono le)).1)
        fun le stands _ _ _ _ _ _ le' between => (ih stands (standsRight.mono le)).2 le' between.swap
    · refine Two.leg_shows (side := c.rightSide t₀.regs) (claim := fun Q => c.Same S T s₀ t₀ P Q) rfl alike.right
        alike.left (fun gets same => same.before .here gets) (fun _ => walk_keeps) standsRight
        (fun le stands => (ih (standsLeft.mono le) stands).2) fun le stands _ _ _ _ _ _ le' between taken run shown => ?_
      exact Two.event_shows alike known (fun _ _ => walk_keeps) between.swap taken
        ((standsLeft.mono le).mono le') (stands.mono le') run shown fun stands stands' => (ih stands stands').1

end Matchmark.Prove.Sat
