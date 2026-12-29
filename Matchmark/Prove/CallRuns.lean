/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls

/-!
# Trial runs of code with calls

A side of a claim runs up to a call of a function that is only named, takes a made-up answer and goes on. This is
a hint for the search and is not trusted.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallRuns

open RV32 Calls

/-- Runs one side with a made-up answer for one call: the names of the functions that it calls, and how it ends. -/
def run (side : Side) (answer : Word) (limit : Nat) (start : Point) : List String × Option Word :=
  match side.follow limit start with
  | .call f back s =>
    let after := side.comeBack (read s.regs 1#5) back ⟨f.results.foldl (write · · answer) s.regs, s.mem⟩
    ([f.name], (side.follow limit after).target)
  | p => ([], p.target)

/-- Whether trial runs of the two sides differ in their calls or in where they end. -/
def differ (c : Calls.Claim) (s : State) (answer : Word) : Bool :=
  run (c.leftSide s.regs) answer 1000 (.at c.function.left [] s) !=
    run (c.rightSide s.regs) answer 1000 (.at c.function.right [] s)

end Matchmark.Prove.CallRuns
