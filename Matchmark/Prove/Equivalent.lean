/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Plan
import Matchmark.Prove.Sat.Solve
import Matchmark.Prove.Workshop

/-!
# Looking for a proof that both pieces of code do the same

The claim turns into clauses about single bits, and a SAT solver looks for a contradiction. If there is one,
its steps make a proof for Lean's kernel, so this settles every claim for which there is time enough. If
there is none, the solver names an input that shows a difference.

Loops are followed round by round, so the number of rounds needs a limit.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Equivalent

open System (FilePath)

/-- How the search ended. -/
inductive Outcome
  | proved (exported : FilePath)
  /--
  a SAT solver found an input that may show a difference: what the registers hold, and what is in the cells of
  memory. It can break a condition of which the clauses say too little, and then it does not count
  -/
  | refuted (input : Input) (memory : List (Sat.Cell × RV32.Word))
  /-- no proof, and what was in the way -/
  | failed (reason : String)

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draft (start : Input) (plans : Sat.Plans) (families : Nat) : Draft :=
  let room := Sat.depthFor families
  let cells := plans.cells.map fun cell => s!"⟨{cell.reg.toNat}#5, {cell.offset.toNat}#32⟩"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.Load"]
    lemmas :=
s!"load_steps last (Matchmark.Prove.Sat.problem claim {cells} {plans.left} {plans.right}) {room} \"steps.txt\"\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_derived claim {cells} ({start.source})
    (by decide +kernel) {plans.left} {plans.right} {room} last (by decide +kernel)" }

/--
Looks for a proof for about this long at most. A loop is followed as far as one of the `inputs` needs it, so
those for which the code takes many steps help. They have to meet the conditions. If that is not enough for
all inputs, the solver names another one.
-/
def prove (w : Workshop) (seconds : Nat) (inputs : List Input := []) : IO Outcome := do
  let start ← match Input.meeting w.claim.assume with
    | .ok start => pure start
    | .error reason => return .failed s!"{reason.capitalize}."
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  let mut inputs := start :: inputs
  let mut before := none
  let mut named := start
  let mut memory := []
  -- every further input makes a plan longer
  for _ in [:searchStepLimit] do
    let plans ← match Sat.plans w.claim inputs with
      | .ok plans => pure plans
      | .error reason => return .failed reason
    -- or it got to the end with the last plan already, and the solver says that something differs there
    if before = some plans then return .refuted named memory
    let some problem := Sat.problem w.claim plans.cells plans.left plans.right
      | return .failed "The plans do not fit."
    match ← Sat.solve w.dir (w.programs / "cadical") problem (← left) (32 + plans.cells.length) with
    | .failed reason => return .failed reason
    | .contradiction steps =>
      match ← w.trySteps steps (draft start plans problem.families.length) (← left) with
      | .ok exported => return .proved exported
      | .error reason => return .failed reason
    | .input rows =>
      named := (rows.take 32).zipIdx.filterMap fun (value, i) =>
        if value = 0#32 then none else some (.ofNat 5 i, value)
      memory := plans.cells.zip (rows.drop 32)
      -- the clauses do not say which parts of memory are apart, so some may have to move
      let some input := named.moved w.claim.assume | return .refuted named memory
      if shows w.claim input.regs searchStepLimit then return .refuted input memory
      -- the cells count from the registers, so they move with them
      if !memory.isEmpty then named := input
      if deadline ≤ (← IO.monoMsNow) then
        return .failed s!"The time was up when {Show.input input} turned out to need more steps."
      before := some plans
      inputs := inputs ++ [input]
  return .failed "Too many inputs turned out to need more steps."

end Matchmark.Prove.Equivalent
