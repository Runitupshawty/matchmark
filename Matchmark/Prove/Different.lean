/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop

/-! # Looking for an input on which the two pieces of code disagree -/

set_option autoImplicit false

namespace Matchmark.Prove.Different

open System (FilePath)

/--
Looks for an input that counts and shows a difference, for at most this long, and proves that it
does. The error says what was tried. Claims with an `obstacle` never get here.
-/
def prove (_w : Workshop) (_seconds : Nat) : IO (Except String (Input × FilePath)) :=
  return .error "the search for differences is not written yet"

end Matchmark.Prove.Different
