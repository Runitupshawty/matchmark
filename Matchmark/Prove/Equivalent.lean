/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop

/-! # Looking for a proof that both pieces of code do the same -/

set_option autoImplicit false

namespace Matchmark.Prove.Equivalent

open System (FilePath)

/-- The modules that the drafts import from Matchmark: path and content. -/
def library : List (String × String) := []

/--
Looks for a proof, for at most this long. The error says why none was found. Claims with an
`obstacle` never get here.
-/
def prove (_w : Workshop) (_seconds : Nat) : IO (Except String FilePath) :=
  return .error "the search for equivalence proofs is not written yet"

end Matchmark.Prove.Equivalent
