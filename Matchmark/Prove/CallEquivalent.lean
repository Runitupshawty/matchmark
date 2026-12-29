/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallDifferent
import Matchmark.Prove.Sat.CallProblem
import Matchmark.Prove.Sat.Solve

/-!
# Looking for a proof that two pieces of code with calls do the same

A claim turns into one problem for a SAT solver (`Matchmark/Prove/Sat/CallProblem.lean`). If the solver finds a
contradiction, its steps make a proof for Lean's kernel.

Code without branches makes the same number of calls for each input, so a trial run tells how far to follow it.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallEquivalent

open CallDifferent (Example)

/-- How the search ended. -/
inductive Outcome
  | proved (exported : System.FilePath)
  /-- no proof, and what was in the way -/
  | failed (reason : String)

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draft (start : Example) (n events families : Nat) : Draft :=
  let room := Sat.depthFor families
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.CallProblem", "Matchmark.Prove.Sat.Load"]
    lemmas :=
s!"load_steps last (Matchmark.Prove.Sat.callProblem claim {n} {events}) {room} \"steps.txt\"

set_option maxHeartbeats 0\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_calls claim ⟨{start.stack.low}, {start.stack.high}⟩
    ⟨{start.registersSource}, fun _ => 0#8⟩ (by decide +kernel) {n} {events} {room} last (by decide +kernel)" }

/-- An example that meets the conditions, with only the registers that they need -/
private def allowed (c : Calls.Claim) : Option Example :=
  let ready (e : Example) := decide (c.function.Ready e.stack e.state.regs)
  let pool := CallDifferent.numbers c
  (List.range 200).findSome? fun seed =>
    let e := Example.ofSeed c pool seed
    if ready e then some (CallDifferent.simplifyWhile ready e) else none

/-- What the solver is asked about a claim, and what a proof needs besides its answer -/
structure Question where
  start : Example
  /-- the most instructions between two calls -/
  n : Nat
  /-- how many times a side stops: at each call, and at the end if it returns -/
  events : Nat
  problem : Sat.Problem

/-- The question about a claim, or why there is none -/
def question (c : Calls.Claim) : Except String Question := do
  let some start := allowed c | throw "The search found no input that meets the conditions."
  let trial := (CallRuns.runs c start.input start.answer).left
  let events := match trial.stop with
    | .noReturn => trial.calls.length
    | _ => trial.calls.length + 1
  let some problem := Sat.callProblem c CallDifferent.steps events
    | throw "The search for proofs does not cover this code."
  return { start, n := CallDifferent.steps, events, problem }

/-- Looks for a proof for about this long at most. -/
def prove (w : Workshop) (c : Calls.Claim) (seconds : Nat) : IO Outcome := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  match question c with
  | .error reason => return .failed reason
  | .ok q =>
    match ← Sat.solve w.dir (w.programs / "cadical") q.problem (← left) with
    | .failed reason => return .failed reason
    | .input _ => return .failed "The solver found values for which a proof does not work."
    | .contradiction steps =>
      match ← w.trySteps steps (draft q.start q.n q.events q.problem.families.length) (← left) with
      | .ok exported => return .proved exported
      | .error reason => return .failed reason

end Matchmark.Prove.CallEquivalent
