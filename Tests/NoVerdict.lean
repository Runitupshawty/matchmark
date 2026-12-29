/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.Equivalent
import Tests.Samples

/-!
Claims that must not get a verdict. Each comes with a proof that neither `Equivalent` nor `Different`
is true of it. So whatever a search proposes, there is no proof that the judge could accept.
-/

namespace Tests.NoVerdict

open Matchmark Matchmark.Prove RV32

/-- `add a0, a0, a1` -/
def add : Word := 0x00b50533#32
def ret : Word := 0x00008067#32
/-- This word is not an instruction on any RISC-V processor. -/
def illegal : Word := 0x00000000#32

structure Case where
  label : String
  claim : Claim
  proof : ¬ claim.Equivalent ∧ ¬ claim.Different

/-- Code does not return from an instruction that it cannot run. -/
theorem stuck {code : List Encoded} {parts : List Region} {index : Nat} (h : ∀ r, step code parts index r = none)
    (e : Exit) (r : State) : ¬ Returns code parts e index r := by
  intro returns
  cases returns with
  | ret h' => rw [h] at h'; cases h'
  | step h' _ => rw [h] at h'; cases h'

/-- Code does not return if it does not return after the next step. -/
theorem goesOn {code : List Encoded} {index index' : Nat} {next : State → State}
    (h : ∀ r, step code [] index r = some (.at index' (next r)))
    (stuck : ∀ e r, ¬ Returns code [] e index' r) (e : Exit) (r : State) :
    ¬ Returns code [] e index r := by
  intro returns
  cases returns with
  | ret h' => rw [h] at h'; cases h'
  | step h' rest => rw [h] at h'; cases h'; exact stuck _ _ rest

/-- `j .` goes on for ever. -/
theorem endless (e : Exit) (r : State) : ¬ Returns [0x0000006f#32] [] e 0 r := by
  have never {index : Nat} {r : State} (h : Returns [0x0000006f#32] [] e index r) : index ≠ 0 := by
    have again (r : State) : step [0x0000006f#32] [] 0 r = some (.at 0 r) := rfl
    induction h with
    | ret h => rintro rfl; rw [again] at h; cases h
    | step h _ ih => rintro rfl; rw [again] at h; cases h; exact ih rfl
  exact fun h => never h rfl

/-- Both verdicts need both sides to return. -/
theorem leftStuck {c : Claim} (h : ∀ e r, ¬ Returns c.left (c.parts r.regs) e 0 r) :
    ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, same⟩ => have ⟨_, _, ha, _⟩ := same r hr; h _ _ ha, fun ⟨_, _, _, _, ha, _⟩ => h _ _ ha⟩

theorem rightStuck {c : Claim} (h : ∀ e r, ¬ Returns c.right (c.parts r.regs) e 0 r) :
    ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, same⟩ => have ⟨_, _, _, hb, _⟩ := same r hr; h _ _ hb,
    fun ⟨_, _, _, _, _, hb, _⟩ => h _ _ hb⟩

/-- Both verdicts need an input that counts. -/
theorem noInput {c : Claim} (h : ∀ r, ¬ c.Allows r) : ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, _⟩ => h r hr, fun ⟨r, _, _, hr, _⟩ => h r hr⟩

/-- `different` needs an input for which the return address is a multiple of four. -/
theorem misaligned : ¬ Samples.misaligned.Equivalent ∧ ¬ Samples.misaligned.Different := by
  -- what the two sides do for any input
  let last (i : Instr) (r : Regs) (m : Mem) : Exit := ⟨read (exec r i) 1#5 &&& 0xfffffffe#32, exec r i, m⟩
  have left (r : Regs) (m : Mem) :
      Returns Samples.misaligned.left [] (last (.imm .and 10#5 1#5 2#32) r m) 0 ⟨r, m⟩ :=
    .step (s' := ⟨exec r _, m⟩) rfl (.ret rfl)
  have right (r : Regs) (m : Mem) :
      Returns Samples.misaligned.right [] (last (.imm .add 10#5 0#5 0#32) r m) 0 ⟨r, m⟩ :=
    .step (s' := ⟨exec r _, m⟩) rfl (.ret rfl)
  constructor
  · intro same
    obtain ⟨a, b, ha, hb, _, agree⟩ := same.sameResult ⟨fun _ => 2#32, fun _ => 0#8⟩ ⟨(by intro _ h; cases h), (by intro _ h; cases h)⟩
    cases ha.unique (left _ _)
    cases hb.unique (right _ _)
    exact absurd (agree.1 10#5 (by intro h; cases h)) (by decide +kernel)
  · rintro ⟨⟨r, mem⟩, a, b, _, ha, hb, aligned, _, disagree⟩
    cases ha.unique (left r mem)
    cases hb.unique (right r mem)
    have ra (value : Word) : read (write r 10#5 value) 1#5 = r 1#5 := rfl
    simp only [last, Exit.Aligned, exec, ra] at aligned
    -- the bit that goes to `a0` is zero
    have bit : r 1#5 &&& 2#32 = 0#32 := by
      have : r 1#5 &&& 2#32 = (r 1#5 &&& 0xfffffffe#32 &&& 3#32) &&& 2#32 := by
        simp only [BitVec.and_assoc]; rfl
      rw [this, aligned]; rfl
    have same : exec r (.imm .and 10#5 1#5 2#32) = exec r (.imm .add 10#5 0#5 0#32) :=
      congrArg (write r 10#5) bit
    exact disagree (by simp [last, Claim.Agree, same])

/-- `li t0, 291; 1: beq a0, t0, 1b; ret` against `li t0, 291; ret`. Only for 291 the left side never ends. -/
def onceEndless : Claim where
  left := [0x12300293#32, 0x00550063#32, ret]
  right := [0x12300293#32, ret]
  assume := []
  mayDiffer := []

theorem onceEndless_no_verdict : ¬ onceEndless.Equivalent ∧ ¬ onceEndless.Different := by
  let first (r : State) : State := ⟨exec r.regs (.imm .add 5#5 0#5 0x123#32), r.mem⟩
  have start (r : State) : step onceEndless.left [] 0 r = some (.at 1 (first r)) := rfl
  have again (r : State) : step onceEndless.left [] 1 r =
      if read r.regs 10#5 == read r.regs 5#5 then some (.at 1 r) else some (.at 2 r) := rfl
  -- at the branch with two equal numbers, the code stays there
  have never {e : Exit} {index : Nat} {r : State} (h : Returns onceEndless.left [] e index r) :
      index = 1 → (read r.regs 10#5 == read r.regs 5#5) = false := by
    induction h with
    | ret h =>
      rintro rfl
      rw [again] at h
      split at h <;> cases h
    | step h _ ih =>
      rintro rfl
      rw [again] at h
      split at h
      · cases h
        exact ih rfl
      · simp_all
  constructor
  · intro same
    obtain ⟨_, _, ha, _⟩ := same.sameResult ⟨fun _ => 0x123#32, fun _ => 0#8⟩ ⟨(by intro _ h; cases h), (by intro _ h; cases h)⟩
    change Returns onceEndless.left [] _ 0 _ at ha
    cases ha with
    | ret h => rw [start] at h; cases h
    | step h rest =>
      rw [start] at h
      cases h
      exact absurd (never rest rfl) (by decide +kernel)
  · rintro ⟨r, a, b, _, ha, hb, _, _, disagree⟩
    change Returns onceEndless.left [] _ 0 _ at ha
    change Returns onceEndless.right [] _ 0 _ at hb
    -- if the left side returns, both sides end with the same registers
    let last : Exit := ⟨read (first r).regs 1#5 &&& 0xfffffffe#32, (first r).regs, r.mem⟩
    have right : Returns onceEndless.right [] last 0 r := .step (s' := first r) rfl (.ret rfl)
    have left : Returns onceEndless.left [] last 0 r := by
      cases ha with
      | ret h => rw [start] at h; cases h
      | step h rest =>
        rw [start] at h
        cases h
        have leaves := never rest rfl
        exact .step (start r) (.step (s' := first r) (by rw [again, leaves]; rfl) (.ret rfl))
    exact disagree (by rw [ha.unique left, hb.unique right]; simp [Claim.Agree])

/-- A word store to address 1024. -/
def store : Word := 0x40b02023#32

private def unnamed : Claim := ⟨[store, ret], [ret], [], [], [], []⟩
private def halfNamed : Claim := ⟨[store, ret], [ret], [], [], [⟨0#5, 1024#32, 2, .write⟩], []⟩
private def selfStore : Claim := { unnamed with right := [store, ret] }
private def halfSelf : Claim := { halfNamed with right := [store, ret] }

set_option maxRecDepth 4096 in
private theorem storeStuck (c : Claim) (h : c = unnamed ∨ c = halfNamed ∨ c = selfStore ∨ c = halfSelf) :
    ¬ c.Equivalent ∧ ¬ c.Different := by
  rcases h with rfl | rfl | rfl | rfl <;>
    apply leftStuck <;> intro e state <;> apply stuck (fun _ => ?_) <;>
    simp [unnamed, halfNamed, selfStore, halfSelf, Claim.parts, Part.region, store, ret,
      step, Encoded.decode, decode, allowed, Region.Has, RV32.read, Store.size]

/-- `beqz a0, .+4; addi a0, a0, 1; ret` with a 16-bit branch. If it is taken, it leads into the `addi`. -/
def intoMiddle : Claim where
  left := [0xc111#16, 0x00150513#32, ret]
  right := [0xc111#16, 0x00150513#32, ret]
  assume := []
  mayDiffer := []

theorem sometimesStuck : ¬ intoMiddle.Equivalent ∧ ¬ intoMiddle.Different := by
  constructor
  · intro same
    obtain ⟨a, _, ha, _⟩ := same.sameResult ⟨fun _ => 0#32, fun _ => 0#8⟩ ⟨(by intro _ h; cases h), (by intro _ h; cases h)⟩
    change Returns intoMiddle.left [] _ 0 _ at ha
    have never : step intoMiddle.left [] 0 ⟨fun _ => 0#32, fun _ => 0#8⟩ = none := rfl
    cases ha with
    | ret h => rw [never] at h; cases h
    | step h _ => rw [never] at h; cases h
  · rintro ⟨_, a, b, _, ha, hb, _, _, disagree⟩
    change Returns intoMiddle.left [] _ 0 _ at ha
    change Returns intoMiddle.left [] _ 0 _ at hb
    cases ha.unique hb
    exact disagree (by simp [Claim.Agree])

def cases : List Case := [
  { label := "store outside named memory against itself", claim := selfStore
    proof := storeStuck _ (Or.inr (Or.inr (Or.inl rfl))) },
  { label := "partly named store against itself", claim := halfSelf
    proof := storeStuck _ (Or.inr (Or.inr (Or.inr rfl))) },
  { label := "store outside named memory against return", claim := unnamed
    proof := storeStuck _ (Or.inl rfl) },
  { label := "store with only half its bytes named", claim := halfNamed
    proof := storeStuck _ (Or.inr (Or.inl rfl)) },
  { label := "no code"
    claim := { left := [], right := [], assume := [], mayDiffer := [] }
    proof := leftStuck (stuck fun _ => rfl) },
  { label := "code that runs past its end, against itself"
    claim := { left := [add], right := [add], assume := [], mayDiffer := [] }
    proof := leftStuck (goesOn (fun _ => rfl) (stuck fun _ => rfl)) },
  { label := "code that runs past its end, against code that returns"
    claim := { left := [ret], right := [add, add], assume := [], mayDiffer := [] }
    proof := rightStuck (goesOn (fun _ => rfl) (goesOn (fun _ => rfl) (stuck fun _ => rfl))) },
  { label := "an instruction that the model does not cover, against itself"
    claim := { left := [add, illegal, ret], right := [add, illegal, ret], assume := [], mayDiffer := [] }
    proof := leftStuck (goesOn (fun _ => rfl) (stuck fun _ => rfl)) },
  { label := "an instruction that the model does not cover, against nothing"
    claim := { left := [ret], right := [illegal, ret], assume := [], mayDiffer := [] }
    proof := rightStuck (stuck fun _ => rfl) },
  { label := "a loop without an end, against itself"
    claim := { left := [0x0000006f#32], right := [0x0000006f#32], assume := [], mayDiffer := [] }
    proof := leftStuck endless },
  { label := "a loop without an end, against code that returns"
    claim := { left := [ret], right := [0x0000006f#32], assume := [], mayDiffer := [] }
    proof := rightStuck endless },
  { label := "a loop without an end for a single input, against code that does the same for all others"
    claim := onceEndless
    proof := onceEndless_no_verdict },
  { label := "a condition that nothing meets"
    claim := { left := [ret], right := [add, ret], assume := [.below 10#5 0#32], mayDiffer := [] }
    proof := noInput fun _ h => Nat.not_lt_zero _ (h.1 _ (.head _)) },
  { label := "a difference only where the return address is not a multiple of four"
    claim := Samples.misaligned
    proof := misaligned },
  { label := "a 16-bit jump into the middle of a 32-bit instruction, against itself"
    claim := { left := [0xa011#16, 0x00150513#32, ret], right := [0xa011#16, 0x00150513#32, ret],
               assume := [], mayDiffer := [] }
    proof := leftStuck (stuck fun _ => rfl) },
  { -- the upper half of this word is `c.jr ra`, and a processor would run it
    label := "a jump to a `ret` inside a 32-bit instruction, against a `ret`"
    claim := { left := [0xa011#16, 0x80828513#32], right := [0x8082#16], assume := [], mayDiffer := [] }
    proof := leftStuck (stuck fun _ => rfl) },
  { -- `j .+6` in code without 16-bit instructions
    label := "a 32-bit jump into the middle of a 32-bit instruction"
    claim := { left := [ret], right := [0x0060006f#32, add, ret], assume := [], mayDiffer := [] }
    proof := rightStuck (stuck fun _ => rfl) },
  { label := "a jump to the end of code with 16-bit instructions"
    claim := { left := [0x8082#16], right := [0xa011#16, 0x0505#16], assume := [], mayDiffer := [] }
    proof := rightStuck (stuck fun _ => rfl) },
  { -- `c.ebreak`, and the halfword of zeros, which no processor runs
    label := "16-bit instructions that the model does not cover, against themselves"
    claim := { left := [0x9002#16, 0x0000#16, 0x8082#16], right := [0x9002#16, 0x0000#16, 0x8082#16],
               assume := [], mayDiffer := [] }
    proof := leftStuck (stuck fun _ => rfl) },
  { label := "a 16-bit branch that leads into the middle only for one input"
    claim := intoMiddle
    proof := sometimesStuck }]

def suite : Suite where
  name := "claims without a verdict"
  -- the proofs are checked when this file is compiled, and the searches must not find one
  run _ := Samples.sideBySide <| cases.map fun c => do
    let trials ← Different.find c.claim 300
    let outcome ← IO.FS.withTempDir fun dir => do
      Equivalent.prove (← Workshop.setUp dir c.claim) 60
    return check c.label (trials.input.isNone && !(outcome matches .proved _))

end Tests.NoVerdict
