/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallLook
import Matchmark.Prove.Obstacle
import Matchmark.Prove.Sat.Solve

/-!
# Looking for a proof that two pieces of code with calls do the same

A claim turns into one problem for a SAT solver (`Matchmark/Prove/Sat/CallProblem.lean`). If the solver finds a
contradiction, its steps make a proof for Lean's kernel.

The proof follows each way through the code that a trial run takes, and has to show that no run takes another one. If
the solver finds an input for another way, runs with this input join the others, and the search begins again.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallEquivalent

open CallDifferent (Example)

/-- How the search ended. -/
inductive Outcome
  | proved (exported : System.FilePath)
  /-- the solver's values show a difference that counts -/
  | different (e : Example)
  /-- no proof, and what was in the way -/
  | failed (reason : String)

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draft (start : Example) (n events families : Nat) (plan : Array Sat.Follow) : Draft :=
  let room := Sat.depthFor families
  let plan := "[" ++ ", ".intercalate (plan.toList.map fun
    | .both => ".both"
    | .yes => ".yes"
    | .no => ".no") ++ "]"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.CallProblem", "Matchmark.Prove.Sat.Load"]
    lemmas :=
s!"def plan : List Matchmark.Prove.Sat.Follow := {plan}

load_steps last (Matchmark.Prove.Sat.callProblem claim {n} {events} plan) {room} \"steps.txt\"

set_option maxHeartbeats 0\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_calls claim ⟨{start.stack.low}, {start.stack.high}⟩
    ⟨{start.registersSource}, fun _ => 0#8⟩ (by decide +kernel) {n} {events} plan {room} last (by decide +kernel)" }

/-- An example that meets the conditions, with only the registers that they need -/
private def allowed (c : Calls.Claim) : Option Example :=
  let ready (e : Example) := decide (c.function.Ready e.stack e.state.regs)
  let pool := CallDifferent.numbers c
  (List.range 200).findSome? fun seed =>
    let e := Example.ofSeed c pool seed
    if ready e then some (CallDifferent.simplifyWhile ready e) else none

open RV32 Calls Sat CallLook

/-- An example with the values of the solver, on the stack and with the return address of `start` -/
private def exampleOf (c : Calls.Claim) (start : Example) (route : Route) (rows : Array Word) : Example := Id.run do
  let value (z : Nat) := rows.getD z 0#32
  let registers := (start.registers.filter fun (i, _) => i = 1#5 ∨ i = 2#5) ++
    (List.range 29).map fun i => (.ofNat 5 (i + 3), value (startRow c.function 0 (i + 3)))
  let mut bytes : List (Word × BitVec 8) := []
  let mut replies : Array CallRuns.Reply := (route.answers.map fun reached =>
    { registers := reached.registers.map fun (i, z) => (i, value z) : CallRuns.Reply }).toArray
  for b in route.bytes do
    let address := (registers.lookup (.ofNat 5 (b.key / 2 ^ 32))).getD 0#32 + .ofNat 32 b.key
    let number := (value b.row).setWidth 8
    -- the latest call that wrote to the byte, and where it is in the part
    let place (x : Spot) : Option Nat :=
      let first := if b.right then x.other else x.own
      if x.use ≠ .read ∧ x.use ≠ .scratch ∧ first / 2 ^ 32 = b.key / 2 ^ 32 ∧ keyFrom first b.key < x.size then
        some (keyFrom first b.key)
      else none
    let writes := (route.answers.take b.calls).zipIdx.reverse.findSome? fun (reached, k) =>
      reached.parts.zipIdx.findSome? fun (x, j) => (place x).map fun n => (k, j, n)
    match writes with
    | none => bytes := (address, number) :: bytes
    | some (k, j, n) => replies := replies.modify k fun r =>
        if start.stack.Has address then { r with parts := ((j, n), number) :: r.parts }
        else { r with bytes := (address, number) :: r.bytes }
  return { start with registers, bytes, replies := replies.toList }

/-- What the solver is asked about a claim, and what a proof needs besides its answer -/
structure Question where
  start : Example
  /-- the most instructions between two stops of a side -/
  n : Nat
  problem : Sat.Problem
  /-- the same question in words, and which ways it follows -/
  look : Look

/-- The first trial runs, which decide which ways the first question follows -/
def trails (c : Calls.Claim) : List Trail :=
  let pool := CallDifferent.numbers c ++ (Array.range 32).map (.ofNat 32)
  (List.range 200).filterMap fun seed =>
    let e := Example.ofSeed c pool seed
    if e.ready c then some (.of c e.input (CallDifferent.guess pool seed)) else none

/-- Trial runs that begin like this example and get other answers behind its last one -/
private def more (c : Calls.Claim) (e : Example) : List Trail :=
  let pool := CallDifferent.numbers c
  let known := e.replies.length
  let runs (e : Example) (seeds : List Nat) := seeds.map fun seed =>
    Trail.of c e.input fun call => if call < known then e.answer call else CallDifferent.guess pool seed (call - known)
  runs e (List.range 64) ++ (e.near c).flatMap (runs · (List.range 4))

/-- The question about a claim along the ways of these trial runs, or why there is none -/
def question (c : Calls.Claim) (trails : List Trail) : Except String Question := do
  let some start := allowed c | throw "The search found no input that meets the conditions."
  let look ← look c trails
  let some problem := Sat.callProblem c CallDifferent.steps look.events look.plan.toList
    | throw "The search for proofs does not cover this code."
  return { start, n := CallDifferent.steps, problem, look }

/-- What the solver's values say -/
inductive Refuted
  /-- they show a difference that counts -/
  | different (e : Example)
  /-- they show what the proof does not show -/
  | failed (reason : String)
  /-- the example takes a way that the question does not follow -/
  | further (e : Example)

/-- What the solver's values say about a question -/
def refuted (c : Calls.Claim) (q : Question) (rows : List Word) : Refuted := Id.run do
  let rows := rows.toArray
  let row (z : Nat) := rows.getD z 0#32
  let counts (guard : Option Lit) := guard.all fun l => (row l.row).getLsbD l.bit == l.value
  let nothing := "The solver's values do not fit the question."
  let some route := q.look.routes.find? fun r => counts r.guard | return .failed nothing
  let e := exampleOf c q.start route rows
  if (CallRuns.compare c e.input e.answer).any (·.counts) && e.holds c then return .different e
  if let some need := q.look.needs.find? fun need => counts need.guard && row need.rows.1 != row need.rows.2 then
    return .failed need.text
  return match route.ending with
    | .through => .failed nothing
    | .apart text => .failed text
    | .cut => .further e

/-- One more than the largest row in the needs and answers -/
def Question.width (q : Question) : Nat :=
  let guard (g : Option Lit) := (g.map (·.row)).getD 0
  let needs := q.look.needs.foldl (fun n need => max n (max (guard need.guard) (max need.rows.1 need.rows.2))) 64
  q.look.routes.foldl (init := needs) (fun n route =>
    let rows := guard route.guard :: route.answers.flatMap (·.registers.map (·.2)) ++ route.bytes.map (·.row)
    rows.foldl max n) + 1

/-- Asks the solver until each way that a run can take is in the question, for about this long at most. -/
def ask (w : Workshop) (c : Calls.Claim) (seconds : Nat) : IO (Except Outcome (Question × String)) := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let mut trails := trails c
  let mut plan := none
  repeat
    match question c trails with
    | .error reason => return .error (.failed reason)
    | .ok q =>
      let now ← IO.monoMsNow
      if now > deadline then
        return .error (.failed s!"The search did not find each way through the code in {seconds} seconds.")
      match ← Sat.solve w.dir (w.programs / "cadical") q.problem (max 1 ((deadline - now) / 1000)) q.width with
      | .failed reason => return .error (.failed reason)
      | .contradiction steps => return .ok (q, steps)
      | .input rows =>
        match refuted c q rows with
        | .different e => return .error (.different e)
        | .failed reason => return .error (.failed (reason ++ note))
        | .further e =>
          if plan == some q.look.plan then
            return .error (.failed ("The search did not find a run for each way through the code." ++ note))
          plan := some q.look.plan
          trails := trails ++ more c e
  return .error (.failed "The search for proofs did not end.")
where
  note := productNote ((c.left ++ c.right).flatMap (·.code))

/-- Looks for a proof for about this long at most. -/
def prove (w : Workshop) (c : Calls.Claim) (seconds : Nat) : IO Outcome := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  match ← ask w c seconds with
  | .error outcome => return outcome
  | .ok (q, steps) =>
    let left := max 1 ((deadline - (← IO.monoMsNow)) / 1000)
    match ← w.trySteps steps (draft q.start q.n q.look.events q.problem.families.length q.look.plan) left with
    | .ok exported => return .proved exported
    | .error reason => return .failed reason

end Matchmark.Prove.CallEquivalent
