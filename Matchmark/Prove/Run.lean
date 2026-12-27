/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# Showing that code returns

The model says what one step is, and that code returns if steps lead to a `ret`. There are two ways
to show this. For one input, `runFor` takes the steps. For all inputs at once, `instructions` lists
what runs until the `ret`.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/--
The most steps that code with branches or jumps gets for one input, in the search and when a proved
difference is shown. A loop of 4094 steps took 52 seconds for the whole comparison, with all the
judge's checkers, on a busy computer.
-/
def searchStepLimit : Nat := 4096

/-- With no regions, a successful step cannot change memory. -/
theorem step_empty_memory {code : List Word} {index : Nat} {r : Regs} {mem : Mem}
    {next : Nat} {s : State} (h : RV32.step code [] index ⟨r, mem⟩ = some (.at next s)) :
    s.mem = mem := by
  simp only [RV32.step] at h
  split at h <;> try simp_all [RV32.allowed, Option.map_eq_some_iff] <;>
    try (rcases h with ⟨_, rfl⟩; rfl)
  all_goals try (split at h)
  all_goals try simp_all [Option.map_eq_some_iff]
  all_goals first | (rcases h with ⟨_, rfl⟩; rfl) | (rcases h with ⟨_, _, _, rfl⟩; rfl)

/-- Runs with no memory regions, carrying the unchanged memory separately. -/
private def runForRegs (code : List Word) : Nat → Nat → Regs → Mem → Option Exit
  | 0, _, _, _ => none
  | n + 1, index, r, mem =>
    match step code [] index ⟨r, mem⟩ with
    | none => none
    | some (.exit e) => some e
    | some (.at index s) => runForRegs code n index s.regs mem

/-- Takes at most `n` steps. `none` means that the code did not return within them. -/
def runFor (code : List Word) (n index : Nat) (s : State) : Option Exit :=
  runForRegs code n index s.regs s.mem

/-- The value of each register. -/
private abbrev Table := Vector Word (2 ^ 5)

private def Table.of (r : Regs) : Table := .ofFn fun i => r ⟨i⟩

private def Table.regs (t : Table) : Regs := fun i => t[i.toFin]

private theorem Table.regs_of (r : Regs) : (Table.of r).regs = r := by
  funext i
  simp [Table.regs, Table.of]

private def runInTable (code : List Word) : Nat → Nat → Table → Mem → Option Exit
  | 0, _, _, _ => none
  | n + 1, index, t, mem =>
    match step code [] index ⟨t.regs, mem⟩ with
    | none => none
    | some (.exit e) => some e
    | some (.at index s) => runInTable code n index (.of s.regs) mem

/--
What compiled code runs in place of `runFor`. Registers are a function, and the one that `exec`
returns works a value out again each time it is asked. Where each value depends on two earlier ones,
that would take twice as long with every step.
-/
private def runFast (code : List Word) (n index : Nat) (s : State) : Option Exit :=
  runInTable code n index (.of s.regs) s.mem

@[csimp] private theorem runFor_eq_runFast : @runFor = @runFast := by
  funext code n index s
  cases s with
  | mk r mem =>
    simp only [runFor, runFast]
    induction n generalizing index r with
    | zero => rfl
    | succ n ih => simp only [runForRegs, runInTable, Table.regs_of, ih]

private theorem returns_of_runForRegs {code : List Word} {e : Exit} {n index : Nat}
    {r : Regs} {mem : Mem} (h : runForRegs code n index r mem = some e) :
    Returns code [] e index ⟨r, mem⟩ := by
  induction n generalizing index r with
  | zero => cases h
  | succ n ih =>
    unfold runForRegs at h
    split at h
    · cases h
    · rename_i hs
      cases h
      exact .ret hs
    · rename_i index' s' hs
      have hm := step_empty_memory hs
      cases s' with
      | mk regs memory =>
        simp only at hm
        subst memory
        exact .step hs (ih h)

theorem returns_of_runFor {code : List Word} {e : Exit} {n index : Nat} {s : State}
    (h : runFor code n index s = some e) : Returns code [] e index s := by
  cases s with
  | mk r mem => exact returns_of_runForRegs h

instance (c : Claim) (r : Regs) : Decidable (c.Allows r) := by
  unfold Claim.Allows
  infer_instance

/-- The decidable part of a disagreement: a return address or register differs. -/
def registerDifference (c : Claim) (a b : Exit) : Prop :=
  a.target ≠ b.target ∨ ∃ i : Reg, i ∉ c.mayDiffer ∧ read a.regs i ≠ read b.regs i

instance (c : Claim) (a b : Exit) : Decidable (registerDifference c a b) := by
  unfold registerDifference
  infer_instance

theorem registerDifference_not_agree {c : Claim} {r : Regs} {a b : Exit}
    (h : registerDifference c a b) : ¬ c.Agree r a b := by
  rintro ⟨target, regs, _⟩
  rcases h with h | ⟨i, hi, h⟩
  · exact h target
  · exact h (regs i hi)

instance (e : Exit) : Decidable e.Aligned := by
  unfold Exit.Aligned
  infer_instance

/--
Whether this input counts, and both sides return within `n` steps to a multiple of four, but do not
agree.
-/
def shows (c : Claim) (r : Regs) (n : Nat) : Bool :=
  match runFor c.left n 0 ⟨r, fun _ => 0#8⟩, runFor c.right n 0 ⟨r, fun _ => 0#8⟩ with
  | some a, some b => c.memory = [] ∧ c.Allows r ∧ a.Aligned ∧ b.Aligned ∧ registerDifference c a b
  | _, _ => false

theorem different_of_shows {c : Claim} {r : Regs} {n : Nat} (h : shows c r n = true) :
    c.Different := by
  unfold shows at h
  split at h
  · rename_i ha hb
    have ⟨empty, allowed, alignedA, alignedB, different⟩ := of_decide_eq_true h
    have parts : c.parts r = [] := by simp [Claim.parts, empty]
    exact ⟨⟨r, fun _ => 0#8⟩, _, _, allowed, parts ▸ returns_of_runFor ha,
      parts ▸ returns_of_runFor hb, alignedA, alignedB, registerDifference_not_agree different⟩
  · cases h

/-- The instructions before the first `ret`. `none` means that the code does not get to one. -/
def instructions : List Word → Option (List Instr)
  | [] => none
  | w :: rest =>
    match decode w with
    | none => none
    | some .ret => some []
    | some (.branch ..) | some (.jump ..) | some (.load ..) | some (.store ..) => none
    | some i => (instructions rest).map (i :: ·)

/-- The most steps that this code gets for one input. Without branches and jumps it needs no limit. -/
def stepLimit (code : List Word) : Nat :=
  (instructions code).elim searchStepLimit (·.length + 1)

/-- The registers after these instructions. -/
def after (code : List Instr) (r : Regs) : Regs := code.foldl exec r

private theorem returns_behind {before code : List Word} {is : List Instr}
    (h : instructions code = some is) (r : Regs) (mem : Mem) :
    Returns (before ++ code) [] ⟨read (after is r) 1#5 &&& 0xfffffffe#32, after is r, mem⟩
      before.length ⟨r, mem⟩ := by
  induction code generalizing before is r with
  | nil => cases h
  | cons w rest ih =>
    unfold instructions at h
    split at h
    · cases h
    · rename_i hw
      cases h
      exact .ret (by simp [step, hw, after])
    · cases h
    · cases h
    · cases h
    · cases h
    · rename_i i hi hb hj hl hs hw
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨js, hjs, rfl⟩ := h
      have next := ih (before := before ++ [w]) hjs (exec r i)
      rw [List.append_assoc, List.length_append] at next
      refine .step (index' := before.length + 1) (s' := ⟨exec r i, mem⟩) ?_ next
      cases i <;> simp_all [step]
      all_goals first | exact False.elim (hb _ _ _ _ rfl rfl rfl rfl) | exact False.elim (hl _ _ _ _ rfl rfl rfl rfl) | exact False.elim (hs _ _ _ _ rfl rfl rfl rfl)

/-- Code that gets to a `ret` returns for every input. -/
theorem returns_of_instructions {code : List Word} {is : List Instr}
    (h : instructions code = some is) (r : Regs) (mem : Mem) :
    Returns code [] ⟨read (after is r) 1#5 &&& 0xfffffffe#32, after is r, mem⟩ 0 ⟨r, mem⟩ :=
  returns_behind (before := []) h r mem

end Matchmark.Prove
