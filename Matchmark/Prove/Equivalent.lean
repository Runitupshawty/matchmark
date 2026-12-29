/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.Sat.Plan
import Matchmark.Prove.Sat.Solve
import Matchmark.Prove.Workshop

/-!
# Looking for a proof that both pieces of code do the same

The claim turns into clauses about single bits, and a SAT solver looks for a contradiction. If there is one,
its steps make a proof for Lean's kernel, so this settles every claim for which there is time enough. If
there is none, the solver names an input. Both sides run with it, because only a run shows a difference.

Loops are followed round by round, so the number of rounds needs a limit.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Equivalent

open System (FilePath)

/-- How the search ended. -/
inductive Outcome
  | proved (exported : FilePath)
  /-- a SAT solver found an input that shows a difference -/
  | different (input : Input)
  /--
  a SAT solver found this input for the cells of a proof, but it shows no difference. It can also break a condition
  of which the clauses say too little
  -/
  | refuted (input : Input) (cells : List Sat.Cell)
  /-- no proof, and what was in the way -/
  | failed (reason : String)

/-- The input with these numbers in cells of memory. If two cells have the same address, the first one counts. -/
private def filled (input : Input) (contents : List (Sat.Cell × RV32.Word)) : Input :=
  { input with bytes := sortedBytes <| contents.flatMap fun (cell, value) => (List.range cell.size).map fun i =>
      (cell.address input.regs + .ofNat 32 i, (value >>> (8 * i)).setWidth 8) }

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draft (start : Input) (plans : Sat.Plans) (families : Nat) : Draft :=
  let room := Sat.depthFor families
  let cells := plans.cells.map fun cell => s!"⟨{cell.reg.toNat}#5, {cell.offset.toNat}#32, {cell.word}⟩"
  let part (a : Sat.Apart) := s!"⟨{a.first}, {a.last}, {a.reg}, {a.down}⟩"
  let table (t : Sat.Table) := s!"⟨{t.index}, {t.reg.toNat}#5, {t.first.toNat}#32, {t.count}⟩"
  let plan (p : Sat.Plan) := s!"⟨{p.steps}, {p.turns}, {p.apart.map part}, {p.split}, {p.tables.map table}⟩"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.Load"]
    lemmas :=
s!"load_steps last (Matchmark.Prove.Sat.problem claim {cells} {plan plans.left} {plan plans.right}) {room}
  \"steps.txt\"\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_derived claim {cells} ({start.source})
    (by decide +kernel) {plan plans.left} {plan plans.right} {room} last (by decide +kernel)" }

/--
Looks for a proof for about this long at most. A loop is followed as far as one of the `inputs` needs it, so
those for which the code takes many steps help. They have to meet the conditions. If that is not enough for
all inputs, the solver names another one.
-/
def prove (w : Workshop) (seconds : Nat) (inputs : List Input := []) : IO Outcome := do
  let start ← match Input.meeting w.claim.assume with
    | .ok start => pure (start.withKnown w.claim)
    | .error reason => return .failed s!"{reason.capitalize}."
  -- the proof needs an input that counts, so the bytes with given numbers must not clash
  let some start := [start, MemoryDifferent.apart w.claim start].find? (decide <| w.claim.Allows ·.state)
    | return .failed "The search found no input that counts: parts with given numbers share a byte and differ in it."
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  let mut inputs := start :: inputs
  let mut before := none
  let mut named := start
  -- every further input makes a plan longer
  for _ in [:searchStepLimit] do
    let plans ← match Sat.plans w.claim inputs with
      | .ok plans => pure plans
      | .error reason => return .failed reason
    -- or it got to the end with the last plan already, and the solver says that something differs there
    if before = some plans then return .refuted named plans.cells
    let some problem := Sat.problem w.claim plans.cells plans.left plans.right
      | return .failed "The plans do not fit."
    match ← Sat.solve w.dir (w.programs / "cadical") problem (← left) (32 + plans.cells.length) with
    | .failed reason => return .failed reason
    | .contradiction steps =>
      match ← w.trySteps steps (draft start plans problem.families.length) (← left) with
      | .ok exported => return .proved exported
      | .error reason => return .failed reason
    | .input rows =>
      let registers := (rows.take 32).zipIdx.filterMap fun (value, i) =>
        if value = 0#32 then none else some (BitVec.ofNat 5 i, value)
      -- the cells count from the registers, so they move with them
      let contents := plans.cells.zip (rows.drop 32)
      named := filled { registers } contents
      -- the clauses do not say which parts of memory are apart, so some may have to move
      let some input := ({ registers } : Input).moved w.claim.assume | return .refuted named plans.cells
      -- nor do they say that two cells are at the same address
      let further := ([input, MemoryDifferent.apart w.claim input].map (filled · contents)).eraseDups
      if let some input := further.findSome? (Different.simplify w.claim) then return .different input
      if !contents.isEmpty then named := filled input contents
      if deadline ≤ (← IO.monoMsNow) then
        return .failed s!"The time was up when {Show.input w.claim input} turned out to need more steps."
      before := some plans
      inputs := inputs ++ further
  return .failed "Too many inputs turned out to need more steps."

end Matchmark.Prove.Equivalent
