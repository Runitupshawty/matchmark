/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Check

/-!
# How far to follow a loop

`problem` needs a plan for each side: after how many steps to give up the place that is still in a loop. Here
some test runs decide that. They go along with the places, and a loop is followed as long as one of them is in
it.

Another input may need more rounds. Then the clauses do not contradict each other, and the solver names such
an input. With that one as another test run, the plan gets longer.

Nothing here is trusted, and nothing is proved about it: with a bad plan there is just no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- A test run on its way: the next instruction, and what the registers hold. -/
private structure Run where
  index : Nat
  values : Array Word

/-- One instruction further. A run that has returned is behind the last instruction, like a place. -/
private def Run.next (code : List Word) (run : Run) : Option Run :=
  let made (index : Nat) (r : Regs) : Run := { index, values := .ofFn fun i : Fin 32 => r (.ofFin i) }
  match RV32.step code run.index fun i => run.values.getD i.toNat 0#32 with
  | none => none
  | some (.at index r) => some (made index r)
  | some (.exit e) => some (made code.length e.regs)

/-- The instructions to which a branch or a jump goes back. There is one of them in every loop. -/
private def heads (code : List Word) : List Nat :=
  List.eraseDups <| code.zipIdx.filterMap fun (word, index) =>
    match decode word with
    | some (.branch _ _ _ offset) | some (.jump offset) =>
      (target code index offset).filter (· ≤ index)
    | _ => none

/-- Why there is no plan if the code goes on for too long. -/
def tooLong : String := "the code may take more steps than Matchmark looks at"

/--
The plan for one side, and what comes out of following it. A place where no test run is any more is given up
if it has come back to the start of a loop, or if the model does not cover its instruction.
-/
private def planFrom (code : List Word) (began : Paths) (inputs : List Input) :
    Except String (List Nat × Paths) := do
  let at' := lines code
  let heads := heads code
  let mut s := began
  let mut runs : List Run := inputs.map fun input =>
    { index := 0, values := .ofFn fun i : Fin 32 => input.regs (.ofFin i) }
  let mut seen : List Nat := []
  let mut plan : List Nat := []
  let mut count := 0
  let mut steps := 0
  while true do
    let index := (s.places.head?.map (·.index)).getD code.length
    if code.length ≤ index then break
    let (here, others) := runs.partition (·.index == index)
    let followed := if here.isEmpty && seen.contains index then none else s.step code at'
    match followed with
    | some after =>
      if steps = max searchStepLimit code.length then throw tooLong
      let some moved := here.mapM (·.next code) | throw notCovered
      if heads.contains index then seen := seen.insert index
      s := after
      runs := moved ++ others
      count := count + 1
      steps := steps + 1
    | none =>
      unless here.isEmpty do throw notCovered
      plan := count :: plan
      s := s.giveUp code
      count := 0
  return ((if count = 0 then plan else count :: plan).reverse, s)
where
  notCovered := "a branch may lead out of the code, or to an instruction that the model does not cover"

/-- A plan for each side with which none of these inputs is still on its way at the end. -/
def plans (c : Claim) (inputs : List Input) : Except String (List Nat × List Nat) := do
  let s := start c.assume
  let some a := Paths.start c.left s .empty | throw "the left side is empty"
  let (left, a) ← planFrom c.left a inputs
  let some b := Paths.start c.right (a.state s.row) a.facts | throw "the right side is empty"
  let (right, _) ← planFrom c.right b inputs
  return (left, right)

end Matchmark.Prove.Sat
