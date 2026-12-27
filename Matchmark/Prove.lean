/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.ArmDifferent
import Matchmark.Prove.Equivalent

/-!
# Looking for a proof

Nothing here is trusted. This code may guess, call solvers and be wrong: whatever it proposes is
judged afterwards, and a bad proposal can only turn into `unknown`.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open System (FilePath)

/-- What the search came up with for a claim. A proof is a file made by `Workshop.try`. -/
inductive Proposal
  | equivalent (exported : FilePath)
  /-- with an input on which the two pieces of code disagree -/
  | different (input : Input) (exported : FilePath)
  | armDifferent (input : ArmDifferent.Input) (exported : FilePath)
  /-- no proof, and why -/
  | none (reason : String)

/--
Looks for a proof of either verdict for about `seconds` at most, using the empty folder `dir` for
its work.
-/
def proposeRv (claim : Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let some reason := obstacle claim then return .none reason
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return deadline - (← IO.monoMsNow)
  let workshop ← Workshop.setUp dir claim
  let different (input : Input) : IO Proposal := do
    match ← Different.prove workshop input (max 10 ((← left) / 1000)) with
    | .ok exported => return .different input exported
    | .error messages =>
      return .none s!"The results differ for {repr input}, but the proof failed: {messages}"
  -- most differences show up at once
  let first ← Different.find claim (min 1000 (← left))
  if let some input := first.input then return ← different input
  let reason ← if first.late > 0 then
      pure <| "Matchmark can prove that two pieces of code do the same only if both return within " ++
        s!"{searchStepLimit} steps for every input that counts."
    else match ← Equivalent.prove workshop ((← left) / 1000) first.longest with
    | .proved exported => return .equivalent exported
    | .solved reason => return .none <|
      s!"{first.text} A SAT solver found that no input can differ, but that is not yet a proof that " ++
      s!"Lean's kernel can check.\n{reason}"
    | .refuted input =>
      if let some input := Different.simplify claim input then return ← different input
      pure <| "A SAT solver named an input, but it shows no difference: the results are the same, " ++
        "or a return address is not a multiple of four."
    | .failed reason => pure reason
  let trials := first.or (← Different.find claim (min 10000 (← left)))
  if let some input := trials.input then return ← different input
  return .none s!"{trials.text} There is no proof that the results are always the same.\n{reason}"

/-- Search Arm inputs and compile a proof when one shows a difference. -/
def proposeArm (claim : Armv6M.Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let some reason := ArmDifferent.obstacle claim then return .none reason
  let trials ← ArmDifferent.find claim (seconds * 1000)
  let some v := trials.input | return .none <|
    s!"In {trials.same} trial runs both sides gave the same results. " ++
    "Matchmark cannot yet prove that Arm code does the same."
  let w ← Workshop.setUpArm dir claim
  match ← ArmDifferent.prove w claim v (max 10 seconds) with
  | .ok exported => return .armDifferent (ArmDifferent.input v) exported
  | .error reason => return .none s!"An input showed a difference, but the proof failed: {reason}"

def propose (claim : Challenge.AnyClaim) (dir : FilePath) (seconds : Nat) : IO Proposal :=
  match claim with
  | .rv32 c => proposeRv c dir seconds
  | .armv6m c => proposeArm c dir seconds

end Matchmark.Prove
