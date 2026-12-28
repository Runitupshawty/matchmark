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
  a SAT solver found an input that may show a difference. It can break a condition of which the clauses say too
  little, and then it does not count
  -/
  | refuted (input : Input)
  /-- no proof, and what was in the way -/
  | failed (reason : String)

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draft (start : Input) (left right : List Nat) (families : Nat) : Draft :=
  let room := Sat.depthFor families
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.Load"]
    lemmas :=
s!"load_steps last (Matchmark.Prove.Sat.problem claim {left} {right}) {room} \"steps.txt\"\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_derived claim ({start.source})
    (by decide +kernel) {left} {right} {room} last (by decide +kernel)" }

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
  -- every further input makes a plan longer
  for _ in [:searchStepLimit] do
    let (leftPlan, rightPlan) ← match Sat.plans w.claim inputs with
      | .ok plans => pure plans
      | .error reason => return .failed reason
    -- or it got to the end with the last plan already, and the solver says that something differs there
    if before = some (leftPlan, rightPlan) then return .refuted named
    let some problem := Sat.problem w.claim leftPlan rightPlan | return .failed "The plans do not fit."
    match ← Sat.solve w.dir (w.programs / "cadical") problem (← left) with
    | .failed reason => return .failed reason
    | .contradiction steps =>
      match ← w.trySteps steps (draft start leftPlan rightPlan problem.families.length) (← left) with
      | .ok exported => return .proved exported
      | .error reason => return .failed reason
    | .input rows =>
      named := rows.zipIdx.filterMap fun (value, i) => if value = 0#32 then none else some (.ofNat 5 i, value)
      -- the clauses do not say which parts of memory are apart, so some may have to move
      let some input := named.moved w.claim.assume | return .refuted named
      if shows w.claim input.regs searchStepLimit then return .refuted input
      if deadline ≤ (← IO.monoMsNow) then
        return .failed s!"The time was up when {Show.input input} turned out to need more steps."
      before := some (leftPlan, rightPlan)
      inputs := inputs ++ [input]
  return .failed "Too many inputs turned out to need more steps."

end Matchmark.Prove.Equivalent
