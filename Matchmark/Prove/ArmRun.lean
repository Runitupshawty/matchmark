/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.ArmClaim

/-! Running Arm code and proving a difference for one input. -/
set_option autoImplicit false
namespace Matchmark.Prove
open Armv6M

def armRun (code : List (BitVec 16)) (aligned : Bool) : Nat → Nat → State → Option Exit
  | 0, _, _ => none
  | n + 1, index, s =>
    match step code aligned index s with
    | none => none
    | some (.exit e) => some e
    | some (.at next s) => armRun code aligned n next s

theorem returns_of_armRun {code : List (BitVec 16)} {aligned : Bool} {e : Exit} {n index : Nat} {s : State}
    (h : armRun code aligned n index s = some e) : Returns code aligned e index s := by
  induction n generalizing index s with
  | zero => cases h
  | succ n ih =>
    unfold armRun at h
    split at h
    · cases h
    · rename_i hs
      cases h
      exact .ret hs
    · rename_i hs
      exact .step hs (ih h)

instance armAllowsDecidable (c : Claim) (s : State) : Decidable (c.Allows s) := by
  unfold Claim.Allows
  infer_instance

instance armAgreeDecidable (c : Claim) (a b : Exit) : Decidable (c.Agree a b) := by
  unfold Claim.Agree
  infer_instance

def armShows (c : Claim) (s : State) (n : Nat) : Bool :=
  match armRun c.left c.align n 0 s, armRun c.right c.align n 0 s with
  | some a, some b => c.Allows s ∧ ¬ c.Agree a b
  | _, _ => false

theorem armDifferent_of_shows {c : Claim} {s : State} {n : Nat}
    (h : armShows c s n = true) : c.Different := by
  unfold armShows at h
  split at h
  · rename_i ha hb
    have ⟨allowed, different⟩ := of_decide_eq_true h
    exact ⟨s, _, _, allowed, returns_of_armRun ha, returns_of_armRun hb, different⟩
  · cases h
end Matchmark.Prove
