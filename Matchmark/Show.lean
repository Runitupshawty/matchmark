/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.ClaimFile

/-!
# Claims in words

Text for people: instructions as assembly, and what a claim compares. No verdict rests on it.
-/

set_option autoImplicit false

namespace Matchmark.Show

open RV32

/-- One instruction word as assembly text, or a note that the model does not cover it. -/
def word (_w : Word) : String :=
  "showing instructions is not written yet"

/-- The whole claim: both pieces of code, which inputs count and which registers are compared. -/
def claim (_claim : Claim) : String :=
  "showing claims is not written yet"

end Matchmark.Show
