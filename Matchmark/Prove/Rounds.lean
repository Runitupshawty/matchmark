/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.InStep
import Matchmark.Prove.Sat.Round
import Matchmark.Prove.Sat.Solve

/-!
# Two loops in step, by the SAT solver

The same proof as in `InStep`, for two loops that go round together with a connecting statement, but each of its
three lemmas comes from the SAT solver: one for the start, one for a round and one for the finish. Each is a problem
in `Matchmark/Prove/Sat/Round.lean`, and `equivalent_of_rounds` turns the three contradictions into a proof.

The solver goes through every way of a round at once, so a branch inside the loop is no obstacle. The statement
still comes from test runs, by `Statement.find`. If the solver names a state that breaks it, `refine` drops what is
false there and tries what is left.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Rounds

open RV32 InStep
open System (FilePath)

/-- A register as Lean source. -/
private def reg (r : Reg) : String := s!"{r.toNat}#5"

/-- A value as Lean source. -/
private def linear (v : Linear) : String :=
  let terms := v.terms.map fun (factor, r) => s!"({num factor}, {reg r})"
  s!"⟨{terms}, {num v.constant}, {num v.perRound}, {num v.forward}, {num v.backward}⟩"

/-- A connecting statement as Lean source. -/
def statementSource (st : Statement) : String :=
  let fact : Fact → String
    | .linear right r v => s!"Matchmark.Prove.InStep.Fact.linear {right} {reg r} {linear v}"
    | .same a b => s!"Matchmark.Prove.InStep.Fact.same {reg a} {reg b}"
  let words := match st.words with
    | some first => s!"some {linear first}"
    | none => "none"
  s!"(⟨{reg st.rounds}, [{", ".intercalate (st.facts.map fact)}], {st.sameMemory}, {st.leftWritten.map reg}, " ++
    s!"{st.rightWritten.map reg}, {st.shift}, {st.leftRounds}, {st.rightRounds}, {words}⟩ : " ++
    "Matchmark.Prove.InStep.Statement)"

/-- How many steps each side may take on one leg: enough for every way through the code. -/
def limitFor (c : Claim) : Nat := 8 * (c.left.length + c.right.length) + 16

/-- The three problems: the start, one round and the finish, with the file for the steps of each. -/
def problems (c : Claim) (st : Statement) (leftHead rightHead : Nat) : List (String × Option Sat.Problem) :=
  let limit := limitFor c
  [("start", Sat.startProblem c st leftHead rightHead limit),
    ("round", Sat.roundProblem c st leftHead rightHead limit),
    ("finish", Sat.finishProblem c st leftHead rightHead limit)]

/-- The proof from the steps in `start.txt`, `round.txt` and `finish.txt`, for problems with these families. -/
def draft (c : Claim) (st : Statement) (leftHead rightHead : Nat) (start : Input) (families : List Nat) : Draft :=
  let rooms := families.map Sat.depthFor
  let args := s!"claim {statementSource st} {leftHead} {rightHead} {limitFor c}"
  let load (name problem : String) (room : Nat) :=
    s!"load_steps {name} (Matchmark.Prove.Sat.{problem} {args}) {room} \"{name}.txt\"\n"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.Round"]
    lemmas := load "start" "startProblem" (rooms.getD 0 0) ++ load "round" "roundProblem" (rooms.getD 1 0) ++
      load "finish" "finishProblem" (rooms.getD 2 0)
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_rounds {args} ({start.source}) (by decide +kernel)
    {rooms.getD 0 0} {rooms.getD 1 0} {rooms.getD 2 0} start (by decide +kernel) round (by decide +kernel)
    finish (by decide +kernel) (by decide +kernel)" }

/-- What came of asking the solver about a statement. -/
inductive Attempt
  | proved (exported : FilePath)
  /-- the first problem without a contradiction, and the input that the solver names -/
  | refuted (name : String) (trial : Option Trial)
  | failed (reason : String)

/-- The rows that say what a refuting input is: none for the finish, where no smaller statement can help. -/
def legsOf (c : Claim) (st : Statement) (leftHead rightHead : Nat) : String → Option Sat.Legs
  | "start" => Sat.startLegs c leftHead rightHead (limitFor c)
  | "round" => Sat.roundLegs c st leftHead rightHead (limitFor c)
  | _ => none

/-- How many rows the solver has to tell for these legs. -/
def rowsFor (legs : Sat.Legs) : Nat :=
  let regs := (List.range 32).flatMap fun i => [legs.left i, legs.right i]
  let now := [.done, .forward, .backward].map legs.now
  1 + (now ++ regs ++ legs.reads.flatMap fun x => [x.address, x.number]).foldl max 31

/-- The input in the solver's rows. Memory holds what the loads read there. -/
def trialOf (c : Claim) (inside : Bool) (legs : Sat.Legs) (rows : List Word) : Trial :=
  let values := rows.toArray
  let row (i : Nat) : Word := values.getD i 0#32
  let regs (rows : Sat.Rows) : Regs := fun i => row (rows i.toNat)
  let start : Regs := fun i => row i.toNat
  let loaded := legs.reads.flatMap fun x => (List.range x.size).map fun i =>
    (row x.address + .ofNat 32 i, (row x.number).extractLsb' (8 * i) 8)
  { start := (⟨[], loaded ++ knownBytes c start⟩ : Input).mem |> (⟨start, ·⟩)
    inside := if inside then some (row ∘ legs.now, regs legs.left, regs legs.right) else none }

/-- Asks the solver about the start, a round and the finish, and tries the proof from its answers. -/
def attempt (w : Workshop) (st : Statement) (leftHead rightHead : Nat) (start : Input) (seconds : Nat) :
    IO Attempt := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  let mut families := []
  for (name, problem) in problems w.claim st leftHead rightHead do
    let some problem := problem | return .failed s!"the {name} has no clauses: a side does not get there"
    let legs := legsOf w.claim st leftHead rightHead name
    match ← Sat.solve w.dir (w.programs / "cadical") problem (← left) ((legs.map rowsFor).getD 32) with
    | .contradiction steps =>
      IO.FS.writeFile (w.dir / s!"{name}.txt") steps
      families := families ++ [problem.families.length]
    | .input rows => return .refuted name (legs.map (trialOf w.claim (name == "round") · rows))
    | .failed reason => return .failed reason
  match ← w.try (draft w.claim st leftHead rightHead start families) (← left) with
  | .ok exported => return .proved exported
  | .error reason => return .failed ("Lean did not get through the steps: " ++ (reason.takeWhile (· ≠ '\n')).toString)

/-- Why there is no proof if the solver refutes a statement. -/
def refuted (name : String) : String := s!"the SAT solver found that the statement may not hold for the {name}"

/-- The proof from this statement, or the first thing that stops it. -/
def proveWith (w : Workshop) (st : Statement) (leftHead rightHead : Nat) (start : Input) (seconds : Nat) :
    IO (Except String FilePath) := do
  match ← attempt w st leftHead rightHead start seconds with
  | .proved exported => return .ok exported
  | .refuted name _ => return .error (refuted name)
  | .failed reason => return .error reason

/--
Looks for a proof from this statement. An input of the solver that breaks parts of the statement drops them, and the
rest is tried again. These inputs are kept: what is left has to hold on all of them, the newest first, and on the
steps from random places, before the solver is asked again. The result has the statements that were tried, the first
one first.
-/
def refine (w : Workshop) (st : Statement) (left right : Loop) (start : Input) (seconds : Nat) :
    IO (Except String FilePath × List Statement) := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let mut st := st
  let mut tried := [st]
  let mut trials : List Trial := []
  -- each time round, the statement loses at least one part
  for _ in [:st.facts.length + 1] do
    match ← attempt w st left.head right.head start (max 1 ((deadline - (← IO.monoMsNow)) / 1000)) with
    | .proved exported => return (.ok exported, tried)
    | .failed reason => return (.error reason, tried)
    | .refuted name none => return (.error (refuted name), tried)
    | .refuted name (some trial) =>
      trials := trial :: trials
      match st.prune w.claim left right (trials ++ randomTrials st w.claim) with
      | .error reason => return (.error s!"{refuted name}: {reason}", tried)
      | .ok smaller =>
        if smaller.facts.length = st.facts.length then return (.error (refuted name), tried)
        st := smaller
        tried := tried ++ [st]
    if deadline ≤ (← IO.monoMsNow) then break
  return (.error "the time was up while parts of the statement were dropped", tried)

/-- Finds the loops and the connecting statement, and looks for a proof from the three problems. -/
def prove (w : Workshop) (seconds : Nat) : IO Outcome := do
  let (left, right) ← match loops w.claim with
    | .ok s => pure s
    | .error reason => return .notCovered reason
  let some start := MemoryDifferent.allowed w.claim | return .failed "the search found no input that counts"
  let st ← match Statement.find w.claim left right with
    | .ok st => pure st
    | .error reason => return .failed reason
  match (← refine w st left right start seconds).1 with
  | .ok exported => return .proved exported
  | .error reason => return .failed reason

/--
Looks for a proof of two loops in step in both ways. The proof with `simp` and `bv_omega` goes first, with half the
time: where both work, the search and the judge are done sooner with it. The solver covers branches in the loop and
around it, which the other does not, and the other covers stores.
-/
def search (w : Workshop) (seconds : Nat) : IO Outcome := do
  let began ← IO.monoMsNow
  let first ← InStep.prove w (seconds / 2)
  if let .proved exported := first then return .proved exported
  let used := ((← IO.monoMsNow) - began) / 1000
  match first, ← prove w (seconds - used) with
  | _, .proved exported => return .proved exported
  | .failed one, .failed two => return .failed s!"{one}\nLoops in step, with the SAT solver: {two}."
  | .failed one, _ => return .failed one
  | _, .failed two => return .failed s!"Loops in step, with the SAT solver: {two}."
  | _, other => return other

end Matchmark.Prove.Rounds
