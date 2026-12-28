/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory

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
    | .below .. | .multipleOf .. | .apart .. => none
  if ∀ cond ∈ conditions, cond.Holds input.regs then some input else none

/-- Why no reachable path returns. Both outcomes of a branch are considered. -/
def codeObstacle (side : String) (code : List Encoded) : Option String := Id.run do
  let words := code.toArray
  let mut pending : List Nat := [0]
  let mut seen : List Nat := []
  let mut unsupported : List Nat := []
  let mut hasBranch := false
  while !pending.isEmpty do
    let index := pending.head!
    pending := pending.tail!
    if index ∉ seen then
      seen := index :: seen
      match words[index]? with
      | none => pure ()
      | some word =>
        match word.decode with
        | none | some (.load ..) | some (.store ..) => unsupported := index :: unsupported
        | some .ret => return none
        | some (.branch _ _ _ offset) =>
          hasBranch := true
          pending := (index + 1) :: ((RV32.target code index offset).toList ++ pending)
        | some (.jump offset) =>
          hasBranch := true
          pending := (RV32.target code index offset).toList ++ pending
        | some _ => pending := (index + 1) :: pending
  match unsupported.mergeSort (· ≤ ·) with
  | index :: _ =>
    let some word := words[index]? | return none
    let instruction := s!"instruction {index + 1} of the {side} code, {word.toHex}"
    if word.decode.isNone then return some s!"the model does not cover {instruction}"
    else return some s!"{instruction}, uses memory, and the claim names none"
  | [] =>
    if hasBranch then return some s!"the {side} code does not get to a `ret`"
    else return some s!"the {side} code does not end with `ret`"

/-- Why neither verdict can be proved for this claim, if that is clear without a search. -/
def obstacle (c : Claim) : Option String :=
  if !c.memory.isEmpty then some "memory claims are not searched yet" else
  if c.assume.any (fun | .multipleOf .. | .apart .. => true | _ => false) then
    some "multiple-of and apart conditions are not searched yet" else
  codeObstacle "left" c.left <|> codeObstacle "right" c.right <|>
    if (Input.meeting c.assume).isNone then some "no input meets the conditions" else none

end Matchmark.Prove
