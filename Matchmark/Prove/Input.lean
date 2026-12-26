/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# Inputs, and claims that no search can settle

Both searches need an input that counts. Some claims can be ruled out before any search starts:
the model does not cover the code, or no input meets the conditions.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/-- What some registers hold when the code is entered. All others hold zero. -/
abbrev Input := List (Reg × Word)

/-- The registers for an input. -/
def Input.regs (input : Input) : Regs :=
  fun i => (input.lookup i).getD 0#32

/--
An input that meets all the conditions, or `none` if there is none. Each condition is about one
register, so each register can be settled by itself: with the value it has to equal, or else with
zero, which is below everything that anything is below.
-/
def Input.meeting (conditions : List Cond) : Option Input :=
  let input : Input := conditions.filterMap fun
    | .eq reg value => some (reg, value)
    | .below .. => none
  if ∀ cond ∈ conditions, cond.Holds input.regs then some input else none

/-- Why this code does not return, if it does not. What comes after its first `ret` never runs. -/
def codeObstacle (side : String) (code : List Word) : Option String :=
  match code.findIdx? fun w => decode w == none || decode w == some .ret || (match decode w with | some (.branch ..) | some (.jump ..) => true | _ => false) with
  | none => some s!"the {side} code does not end with `ret`"
  | some n =>
    let w := code.getD n 0
    if decode w = some .ret then none
    else if (match decode w with | some (.branch ..) | some (.jump ..) => true | _ => false) then
      some s!"the search does not yet cover branches or jumps in the {side} code"
    else some s!"the model does not cover instruction {n + 1} of the {side} code, {w.toHex}"

/-- Why neither verdict can be proved for this claim, if that is clear without a search. -/
def obstacle (c : Claim) : Option String :=
  codeObstacle "left" c.left <|> codeObstacle "right" c.right <|>
    if (Input.meeting c.assume).isNone then some "no input meets the conditions" else none

end Matchmark.Prove
