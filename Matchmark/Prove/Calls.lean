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

end Matchmark.Calls
