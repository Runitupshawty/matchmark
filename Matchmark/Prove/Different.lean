/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Workshop

/-! # Looking for an input on which the two pieces of code disagree -/

set_option autoImplicit false

namespace Matchmark.Prove.Different

open RV32
open System (FilePath)

/-- What some registers hold when the code is entered. All others hold zero. -/
abbrev Input := List (Reg × Word)

/-- The registers for an input. -/
def Input.regs (input : Input) : Regs :=
  fun i => (input.lookup i).getD 0#32

/--
Looks for an input that counts and shows a difference, for at most this long, and proves that it
does. The error says what was tried.
-/
def prove (_w : Workshop) (_seconds : Nat) : IO (Except String (Input × FilePath)) :=
  return .error "the search for differences is not written yet"

end Matchmark.Prove.Different
