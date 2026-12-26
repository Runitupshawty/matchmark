/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Workshop

/-!
# Looking for a proof

Nothing here is trusted. This code may guess, call solvers and be wrong: whatever it proposes is
judged afterwards, and a bad proposal can only turn into `unknown`.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open System (FilePath)

/-- What the search came up with for a claim. -/
inductive Proposal
  /-- a file with an exported proof of this verdict -/
  | proof (verdict : Verdict) (exported : FilePath)
  /-- no proof, and why -/
  | none (reason : String)

/-- Looks for a proof of either verdict, using the empty folder `dir` for its work. -/
def propose (_claim : Claim) (_dir : FilePath) : IO Proposal :=
  return .none "the proof search is not written yet"

end Matchmark.Prove
