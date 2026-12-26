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
Looks for a proof of either verdict for at most about `seconds`, using the empty folder `dir` for
its work. Differences come first, because trying inputs is quick.
-/
def propose (claim : Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let some reason := obstacle claim then return .none reason
  let workshop ← Workshop.setUp dir claim Equivalent.library
  let (found, tried) ← Different.find claim (1000 * seconds)
  if let some input := found then
    match ← Different.prove workshop input seconds with
    | .ok exported => return .different input exported
    | .error messages =>
      return .none s!"The results differ for {repr input}, but the proof failed: {messages}"
  match ← Equivalent.prove workshop seconds with
  | .ok exported => return .equivalent exported
  | .error reason => return .none s!"{tried} inputs gave the same results.\n{reason}"

end Matchmark.Prove
