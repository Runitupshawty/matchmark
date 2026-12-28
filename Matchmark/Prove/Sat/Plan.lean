/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Check
import Matchmark.Show

/-!
# How far to follow a loop

`problem` needs a plan for each side: after how many steps to give up the first place that is still on its
way. Here some test runs decide that. They go along with the places, and a loop is followed as long as one of
them is in it.

Another input may need more rounds. Then the clauses do not contradict each other, and the solver names such
an input. With that one as another test run, the plan gets longer.

Nothing here is trusted, and nothing is proved about it: with a bad plan there is just no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- A test run on its way: the next instruction, what the registers hold, and the steps so far. -/
private structure Run where
  input : Input
  index : Nat
  values : Array Word
  steps : Nat

private def Run.start (input : Input) : Run :=
  { input, index := 0, values := .ofFn fun i : Fin 32 => input.regs (.ofFin i), steps := 0 }

/-- One instruction further. A run that has returned is behind the last instruction, like a place. -/
private def Run.next (code : List Encoded) (run : Run) : Option Run :=
  let at' (index : Nat) (r : Regs) : Run :=
    { run with index, values := .ofFn fun i : Fin 32 => r (.ofFin i), steps := run.steps + 1 }
  match RV32.step code [] run.index ⟨fun i => run.values.getD i.toNat 0#32, fun _ => 0#8⟩ with
  | none => none
  | some (.at index s) => some (at' index s.regs)
  | some (.exit e) => some (at' code.length e.regs)

/-- The instructions to which a branch or a jump goes back. Every loop has one. -/
private def heads (code : List Encoded) : List Nat :=
  List.eraseDups <| code.zipIdx.filterMap fun (word, index) =>
    match word.decode with
    | some (.branch _ _ _ offset) | some (.jump offset) =>
      (target code index offset).filter (· ≤ index)
    | _ => none

/-- Why the places cannot go on at the instruction that this run has got to. -/
private def Run.stuck (c : Claim) (side : String) (code : List Encoded) (run : Run) : String :=
  let word := code.getD run.index (.word 0#32)
  let why := match word.decode with
    | none => "which the model does not cover"
    | some (.load ..) | some (.store ..) => "which " ++ usesMemory c
    | some _ =>
      -- inside the code all other calculations go on, and so do these if both numbers are the same in every run
      if word.needsM && run.index + 1 < code.length then
        "which multiplies or divides numbers that depend on the input. " ++
          "Matchmark cannot prove yet that such code does the same"
      -- perhaps this run stays in the code, but a branch has two ways
      else "which can lead out of the code"
  s!"With {Show.input run.input}, the {side} code gets to instruction {run.index + 1}, {word.toHex}, {why}."

/--
The plan for one side, and what comes out of following it. A place where no test run is any more is given up
if it has come back to the start of a loop, or if the model does not cover what it does next.
-/
private def planFrom (c : Claim) (side : String) (code : List Encoded) (began : Paths) (inputs : List Input) :
    Except String (List Nat × Paths) := do
  let at' := lines code
  let heads := heads code
  let limit := stepLimit code
  let mut s := began
  let mut runs := inputs.map Run.start
  let mut seen : List Nat := []
  let mut plan : List Nat := []
  -- the steps since a place was given up, and all of them
  let mut count := 0
  let mut steps := 0
  while true do
    let index := (s.places.head?.map (·.index)).getD code.length
    if code.length ≤ index then break
    let (here, others) := runs.partition (·.index == index)
    match if here.isEmpty && seen.contains index then none else s.step code at' with
    | none =>
      if let run :: _ := here then throw (run.stuck c side code)
      plan := count :: plan
      s := s.giveUp code
      count := 0
    | some after =>
      let moved := here.filterMap (·.next code)
      if let some run := moved.find? (limit < ·.steps) then
        throw <| s!"With {Show.input run.input}, the {side} code does not return within {limit} steps, " ++
          "and a proof has to follow every step."
      -- the places go both ways at a branch, so they take more steps than a run
      if max (4 * searchStepLimit) code.length ≤ steps then
        throw s!"The {side} code can take so many ways that Matchmark does not follow all of them."
      if heads.contains index then seen := seen.insert index
      s := after
      runs := moved ++ others
      count := count + 1
      steps := steps + 1
  return ((count :: plan).reverse, s)

/--
A plan for each side with which all of these inputs get to the end. The error says why there is none. The
inputs have to meet the conditions.
-/
def plans (c : Claim) (inputs : List Input) : Except String (List Nat × List Nat) := do
  let s := start c.assume
  let some a := Paths.start c.left s .empty | throw "The left side is empty."
  let (left, a) ← planFrom c "left" c.left a inputs
  let some b := Paths.start c.right (a.state s.row) a.facts | throw "The right side is empty."
  let (right, _) ← planFrom c "right" c.right b inputs
  return (left, right)

end Matchmark.Prove.Sat
