/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Calls

/-!
# Facts about the definitions for code that calls other functions

They show that the definitions in `Matchmark/Trusted/Calls.lean` fit together:

* `Claim.not_different_of_equivalent`: no claim can get both verdicts.
* `Function.Alike.answers`: there is always something that a named function can answer. So a run that goes on
  "for all answers" goes on.
* `Claim.Equivalent.meets`: what the answer `equivalent` says about runs in which the named functions run too.
-/

namespace Matchmark.Calls

open RV32

theorem byte_of_has {g : Region} {a : Word} (h : g.Has a 1) : ∃ n < g.size, a = g.base + .ofNat 32 n := by
  refine ⟨(a - g.base).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem Partners.mono {memory memory' : List Memory} {S T : Stack} {r q : Regs} {a b : Word}
    (h : ∀ p ∈ memory, p ∈ memory') (hab : Partners memory S T r q a b) : Partners memory' S T r q a b := by
  cases hab with
  | part hp hn => exact .part (h _ hp) hn
  | outside left right => exact .outside left right

/-- What differs for sure is not the same for all answers. -/
theorem Claim.Differ.not_same {c : Claim} {S : Stack} {s₀ : State} {p q : Point} (h : c.Differ S s₀ p q) :
    ¬ c.Same S S s₀ s₀ p q := by
  induction h with
  | exit left right _ _ differ =>
    intro same
    cases same with
    | call left' => cases left.unique left'
    | exit left' right' backLeft backRight answers =>
      cases left.unique left'
      cases right.unique right'
      rcases differ with h | ⟨i, hi, h⟩ | ⟨address, h, out | ⟨p, hp, has, use⟩⟩
      · exact h (backLeft.trans backRight.symm)
      · by_cases result : i ∈ c.function.results
        · exact h (answers.results i result)
        · have stays := hi.resolve_right result
          exact h ((answers.left.registers i stays result).trans (answers.right.registers i stays result).symm)
      · exact h (answers.bytes _ _ (.outside out out))
      · obtain ⟨n, hn, rfl⟩ := byte_of_has has
        exact h (answers.bytes _ _ (.part (List.mem_filter.2 ⟨hp, decide_eq_true use⟩) hn))
  | event left right _ _ differ =>
    intro same
    cases same with
    | exit left' right' | call left' right' =>
      cases left.unique left'
      cases right.unique right'
      exact differ rfl
  | arguments left right _ _ differ =>
    intro same
    cases same with
    | exit left' => cases left.unique left'
    | call left' right' alike _ =>
      cases left.unique left'
      cases right.unique right'
      rcases differ with ⟨i, hi, h⟩ | ⟨p, hp, use, n, hn, h⟩
      · exact h (alike.registers i (.inl hi))
      · exact h (alike.bytes _ _ (.part (List.mem_filter.2 ⟨hp, decide_eq_true use⟩) hn))
  | later left right _ returns answers _ _ _ ih =>
    intro same
    cases same with
    | exit left' => cases left.unique left'
    | call left' right' _ rest =>
      cases left.unique left'
      cases right.unique right'
      exact ih (rest returns _ _ answers)

/-- A call that counts looks the same on both sides when both begin in the same state, on the same stack. -/
theorem Function.Ready.alike {f : Function} {S : Stack} {s : State} (h : f.Ready S s.regs) : f.Alike S S s s where
  left := h
  right := h
  registers _ _ := rfl
  bytes a b hab := by cases hab <;> rfl
  shape a b a' b' hab hab' := by cases hab <;> cases hab' <;> exact Iff.rfl

/-- No claim can get both verdicts. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨S, s, ready, differ⟩
  exact differ.not_same (h.sameResult S S s s ready.alike)

theorem has_byte {g : Region} {n : Nat} (hn : n < g.size) : g.Has (g.base + .ofNat 32 n) 1 := by
  have small : (g.base + BitVec.ofNat 32 n - g.base).toNat ≤ n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_le ..
  exact Nat.le_trans (Nat.succ_le_succ small) hn

/-- Whatever a function gets, there is something that it can answer. -/
theorem Function.Alike.answers {f : Function} {S T : Stack} {s t : State} (h : f.Alike S T s t) :
    ∃ s' t', f.Answers S T s t s' t' := by
  let clear (r : Regs) : Regs := fun i => if i ∈ f.results then 0#32 else r i
  have stays (r : Regs) (i : Reg) (hi : i ∉ f.results) : RV32.read (clear r) i = RV32.read r i := by
    unfold RV32.read
    rw [show clear r i = r i from ite_eq_right hi]
  have cleared (r : Regs) (i : Reg) (hi : i ∈ f.results) : RV32.read (clear r) i = 0#32 := by
    unfold RV32.read
    rw [show clear r i = 0#32 from ite_eq_left hi, ite_self]
  let fills := f.memory.filter (·.use = .fill)
  have all {use : Memory → Bool} {a b : Word} (hab : Partners (f.memory.filter use) S T s.regs t.regs a b) :
      Partners f.memory S T s.regs t.regs a b := hab.mono fun _ hp => (List.mem_filter.1 hp).1
  let filled (b : Word) : BitVec 8 :=
    @dite _ (∃ a, Partners fills S T s.regs t.regs a b) (Classical.propDecidable _) (fun e => s.mem e.choose)
      fun _ => t.mem b
  refine ⟨⟨clear s.regs, s.mem⟩, ⟨clear t.regs, filled⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i _ hi => stays _ i hi, fun _ _ _ _ => rfl⟩
  · refine ⟨fun i _ hi => stays _ i hi, fun b inside _ only => dite_eq_right ?_⟩
    rintro ⟨a, hab⟩
    cases hab with
    | outside _ right => exact right inside
    | part hp hn =>
      obtain ⟨hp, use⟩ := List.mem_filter.1 hp
      cases (only _ hp (has_byte hn)).symm.trans (of_decide_eq_true use)
  · intro i hi
    exact (cleared _ i hi).trans (cleared _ i hi).symm
  · intro a b hab
    change s.mem a = filled b
    by_cases e : ∃ a, Partners fills S T s.regs t.regs a b
    · rw [show filled b = s.mem e.choose from dite_eq_left e]
      rw [(h.shape _ _ _ _ (all hab) (all e.choose_spec)).2 rfl]
    · rw [show filled b = t.mem b from dite_eq_right e]
      refine h.bytes a b ?_
      cases hab with
      | outside left right => exact .outside left right
      | @part p hp n hn =>
        have inMemory := (List.mem_filter.1 hp).1
        have reads : p.use ≠ .fill := fun use =>
          e ⟨_, .part (List.mem_filter.2 ⟨inMemory, decide_eq_true use⟩) hn⟩
        exact .part (List.mem_filter.2 ⟨inMemory, decide_eq_true reads⟩) hn

/-! ## Runs in which the named functions run too -/

/--
From this point the run ends with `e` when the named functions do what `world` says: `world f s s'` means that `f`,
called in the state `s`, can return in the state `s'`.
-/
inductive Side.Ends (side : Side) (world : Function → State → State → Prop) (e : Exit) : Point → Prop
  | exit {p : Point} (stops : side.Stops p (.exit e)) : side.Ends world e p
  | call {p : Point} {f : Function} {back : List Word} {s s' : State} (stops : side.Stops p (.call f back s))
      (returns : world f s s') (rest : side.Ends world e (side.comeBack (RV32.read s.regs 1#5) back s')) :
      side.Ends world e p

/--
The condition on a function that is only named, when `left s s'` means that the code on the left, called in the state
`s`, can return in the state `s'`, and `right` means the same for the code on the right: called in states that are
alike, both return, with answers that fit together.
-/
def Function.Meets (f : Function) (left right : State → State → Prop) : Prop :=
  ∀ S T s t, f.Alike S T s t →
    (∃ s', left s s') ∧ (∃ t', right t t') ∧ ∀ s' t', left s s' → right t t' → f.Answers S T s t s' t'

/-- The function that is compared, called in the state `s`, can return to its caller in the state `s'`, on the left -/
def Claim.leftRun (c : Claim) (world : Function → State → State → Prop) (s s' : State) : Prop :=
  (c.leftSide s.regs).Ends world ⟨RV32.read s.regs 1#5 &&& 0xfffffffe#32, s'.regs, s'.mem⟩ (.at c.function.left [] s)

/-- and on the right. -/
def Claim.rightRun (c : Claim) (world : Function → State → State → Prop) (s s' : State) : Prop :=
  (c.rightSide s.regs).Ends world ⟨RV32.read s.regs 1#5 &&& 0xfffffffe#32, s'.regs, s'.mem⟩ (.at c.function.right [] s)

theorem Side.goTo_call {side : Side} {pc : Word} {back back' : List Word} {s s' : State} {f : Function}
    (h : side.goTo pc back s = .call f back' s') : ∃ a, (a, f) ∈ side.named := by
  unfold Side.goTo at h
  split at h
  · next found => cases h; exact ⟨_, List.mem_of_find?_eq_some found⟩
  · cases h

theorem Side.comeBack_call {side : Side} {ra : Word} {back back' : List Word} {s s' : State} {f : Function}
    (h : side.comeBack ra back s = .call f back' s') : ∃ a, (a, f) ∈ side.named := by
  unfold Side.comeBack at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact side.goTo_call h
    · cases h

theorem Side.next_call {side : Side} {pc : Word} {back back' : List Word} {s s' : State} {f : Function}
    (h : side.next pc back s = .call f back' s') : ∃ a, (a, f) ∈ side.named := by
  unfold Side.next at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact side.goTo_call h
    · exact side.goTo_call h
    · exact side.goTo_call h
    · exact side.comeBack_call h
    · split at h
      · exact side.goTo_call h
      · cases h

theorem Side.Stops.known {side : Side} {p x : Point} (h : side.Stops p x)
    (first : ∀ f back s, p = .call f back s → ∃ a, (a, f) ∈ side.named) :
    ∀ f back s, x = .call f back s → ∃ a, (a, f) ∈ side.named := by
  induction h with
  | call => exact first
  | exit => exact first
  | next _ ih => exact ih fun _ _ _ h => side.next_call h

theorem Claim.Same.ends {c : Claim} {S T : Stack} {s₀ t₀ : State} {left right : Function → State → State → Prop}
    (named : ∀ f ∈ c.calls, f.returns = true ∧ f.Meets (left f) (right f)) {p q : Point} (h : c.Same S T s₀ t₀ p q)
    (first : ∀ f back s, p = .call f back s → ∃ a, (a, f) ∈ (c.leftSide s₀.regs).named) :
    (∃ a, (c.leftSide s₀.regs).Ends left a p) ∧ (∃ b, (c.rightSide t₀.regs).Ends right b q) ∧
      ∀ a b, (c.leftSide s₀.regs).Ends left a p → (c.rightSide t₀.regs).Ends right b q →
        a.target = RV32.read s₀.regs 1#5 &&& 0xfffffffe#32 ∧ b.target = RV32.read t₀.regs 1#5 &&& 0xfffffffe#32 ∧
          c.function.Answers S T s₀ t₀ ⟨a.regs, a.mem⟩ ⟨b.regs, b.mem⟩ := by
  induction h with
  | exit stopsLeft stopsRight backLeft backRight answers =>
    refine ⟨⟨_, .exit stopsLeft⟩, ⟨_, .exit stopsRight⟩, fun a b ha hb => ?_⟩
    cases ha with
    | call stops => cases stops.unique stopsLeft
    | exit stops =>
      cases hb with
      | call stops => cases stops.unique stopsRight
      | exit stops' =>
        cases stops.unique stopsLeft
        cases stops'.unique stopsRight
        exact ⟨backLeft, backRight, answers⟩
  | @call p q f back back' s t stopsLeft stopsRight alike _ ih =>
    have known : f ∈ c.calls := by
      obtain ⟨a, ha⟩ := stopsLeft.known first f back s rfl
      obtain ⟨g, hg, h⟩ := List.mem_map.1 ha
      cases h
      exact hg
    obtain ⟨returns, meets⟩ := named f known
    obtain ⟨⟨s', hs⟩, ⟨t', ht⟩, answers⟩ := meets S T s t alike
    have after (s' t' : State) (hs : left f s s') (ht : right f t t') :=
      ih returns s' t' (answers s' t' hs ht) fun _ _ _ h => Side.comeBack_call h
    refine ⟨?_, ?_, fun a b ha hb => ?_⟩
    · obtain ⟨a, ha⟩ := (after s' t' hs ht).1
      exact ⟨a, .call stopsLeft hs ha⟩
    · obtain ⟨b, hb⟩ := (after s' t' hs ht).2.1
      exact ⟨b, .call stopsRight ht hb⟩
    · cases ha with
      | exit stops => cases stops.unique stopsLeft
      | call stops hs restLeft =>
        cases hb with
        | exit stops => cases stops.unique stopsRight
        | call stops' ht restRight =>
          cases stops.unique stopsLeft
          cases stops'.unique stopsRight
          exact (after _ _ hs ht).2.2 a b restLeft restRight

/--
What an answer `equivalent` says about the programs. If each named function meets its condition on the two sides, then
the function that is compared meets the same condition. So an answer about a function is what the answers about its
callers need to know of it.
-/
theorem Claim.Equivalent.meets {c : Claim} (h : c.Equivalent) {left right : Function → State → State → Prop}
    (named : ∀ f ∈ c.calls, f.returns = true ∧ f.Meets (left f) (right f)) :
    c.function.Meets (c.leftRun left) (c.rightRun right) := by
  intro S T s t alike
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, all⟩ := (h.sameResult S T s t alike).ends named (by rintro _ _ _ ⟨⟩)
  obtain ⟨backLeft, backRight, _⟩ := all a b ha hb
  refine ⟨⟨⟨a.regs, a.mem⟩, ?_⟩, ⟨⟨b.regs, b.mem⟩, ?_⟩, fun s' t' hs ht => (all _ _ hs ht).2.2⟩
  · unfold Claim.leftRun; rw [← backLeft]; exact ha
  · unfold Claim.rightRun; rw [← backRight]; exact hb

end Matchmark.Calls
