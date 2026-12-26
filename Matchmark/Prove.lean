/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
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
  /-- no proof, and why -/
  | none (reason : String)

/--
Looks for a proof of either verdict for about `seconds` at most, using the empty folder `dir` for
its work.
-/
def propose (claim : Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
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
  let (found, tried) ← Different.find claim (min 1000 (← left))
  if let some input := found then return ← different input
  let reason ← match ← Equivalent.prove workshop ((← left) / 1000) with
    | .proved exported => return .equivalent exported
    | .solved reason => return .none <|
      s!"{tried} inputs gave the same results, and a SAT solver found that no input can differ. " ++
      s!"That is not yet a proof that Lean's kernel can check.\n{reason}"
    | .refuted input =>
      if let some input := Different.simplify claim input then return ← different input
      pure <| "A SAT solver named an input, but it shows no difference: the results are the same, " ++
        "or a return address is not a multiple of four."
    | .failed reason => pure reason
  let (found, more) ← Different.find claim (min 10000 (← left))
  if let some input := found then return ← different input
  return .none <| s!"{tried + more} inputs gave the same results, but there is no proof that all " ++
    s!"inputs do.\n{reason}"

end Matchmark.Prove
