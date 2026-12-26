/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Challenge

/-!
# Looking for a proof

Nothing here is trusted. This code may guess, call solvers and be wrong: whatever it proposes is
judged afterwards, and a bad proposal can only turn into `unknown`.
-/

set_option autoImplicit false

namespace Matchmark.Prove

/-- What the search came up with for a claim. -/
inductive Proposal
  /-- the Lean source of a file that proves this verdict -/
  | proof (verdict : Verdict) (solution : String)
  /-- no proof, and why -/
  | none (reason : String)

/-- Looks for a proof of either verdict. -/
def propose (_ : Claim) : IO Proposal :=
  return .none "the proof search is not written yet"

end Matchmark.Prove
