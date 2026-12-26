/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Tests.Suite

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
theorem stuck {code : List Word} {index : Nat} (h : ∀ r, step code index r = none) (e : Exit)
    (r : Regs) : ¬ Returns code e index r := by
  intro returns
  cases returns with
  | ret h' => rw [h] at h'; cases h'
  | step h' _ => rw [h] at h'; cases h'

/-- Code does not return if it does not return after the next step. -/
theorem goesOn {code : List Word} {index index' : Nat} {next : Regs → Regs}
    (h : ∀ r, step code index r = some (.at index' (next r)))
    (stuck : ∀ e r, ¬ Returns code e index' r) (e : Exit) (r : Regs) :
    ¬ Returns code e index r := by
  intro returns
  cases returns with
  | ret h' => rw [h] at h'; cases h'
  | step h' rest => rw [h] at h'; cases h'; exact stuck _ _ rest

/-- Both verdicts need both sides to return. -/
theorem leftStuck {c : Claim} (h : ∀ e r, ¬ Returns c.left e 0 r) :
    ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, same⟩ => have ⟨_, _, ha, _⟩ := same r hr; h _ _ ha, fun ⟨_, _, _, _, ha, _⟩ => h _ _ ha⟩

theorem rightStuck {c : Claim} (h : ∀ e r, ¬ Returns c.right e 0 r) :
    ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, same⟩ => have ⟨_, _, _, hb, _⟩ := same r hr; h _ _ hb,
    fun ⟨_, _, _, _, _, hb, _⟩ => h _ _ hb⟩

/-- Both verdicts need an input that counts. -/
theorem noInput {c : Claim} (h : ∀ r, ¬ c.Allows r) : ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, _⟩ => h r hr, fun ⟨r, _, _, hr, _⟩ => h r hr⟩

def cases : List Case := [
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
  { label := "a condition that nothing meets"
    claim := { left := [ret], right := [add, ret], assume := [.below 10#5 0#32], mayDiffer := [] }
    proof := noInput fun _ h => Nat.not_lt_zero _ (h _ (.head _)) }]

def suite : Suite where
  name := "claims without a verdict"
  -- the proofs are checked when this file is compiled; the search has to say why it gives up
  run := return .all <| cases.map fun c => check c.label (obstacle c.claim).isSome

end Tests.NoVerdict
