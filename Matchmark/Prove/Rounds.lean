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
lemmas comes from the SAT solver: one for the start, one for a round and one for the finish. Each is a problem
in `Matchmark/Prove/Sat/Round.lean`, and `equivalent_of_rounds` turns the three contradictions into a proof. A loop
behind a check for no rounds needs a fourth lemma, for the inputs that do not get to it, and
`equivalent_of_rounds_behind_check`.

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

/-- A calculated value as Lean source. -/
private def expr : Expr → String
  | .reg r => s!"(.reg {reg r})"
  | .count c => s!"(.count {short c})"
  | .const w => s!"(.const {num w})"
  | .op o a b => s!"(.op {short o} {expr a} {expr b})"
  | .imm o a w => s!"(.imm {short o} {expr a} {num w})"

/-- A value as Lean source. -/
private def linear (v : Linear) : String :=
  let terms := v.terms.map fun t => s!"⟨{num t.factor}, {expr t.value}⟩"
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

/-- What the proof needs to know about loops that a side may not get to, because there is no step to do. -/
structure Behind where
  /-- how many more times each side comes to where they meet, after the first time, until one step is done -/
  more : Nat × Nat
  /-- an instruction on every way round the loop, for each side -/
  leftBack : Nat
  rightBack : Nat

/-- The instructions at which the two sides meet. -/
structure Meeting where
  left : Nat
  right : Nat
  /-- if they first meet with one step done -/
  behind : Option Behind := none

/-- Where the loops of both sides meet, with this many rounds in a step. -/
def Meeting.of (st : Statement) (left right : Loop) : Meeting where
  left := left.head
  right := right.head
  behind := do return ⟨← st.ahead left right, ← left.back, ← right.back⟩

/-- One of the lemmas that the solver proves. -/
structure Part where
  /-- the name of the lemma, and of the file for its steps -/
  name : String
  /-- the problem as Lean source -/
  source : String
  problem : Option Sat.Problem
  /-- the rows that say what a refuting input is, if a smaller statement can help -/
  legs : Unit → Option Sat.Legs := fun _ => none

/-- The lemmas for a proof from this statement, in the order in which the theorem takes them. -/
def parts (c : Claim) (st : Statement) (at' : Meeting) : List Part :=
  let ⟨left, right, behind⟩ := at'
  let limit := limitFor c
  let source (problem more : String) :=
    s!"Matchmark.Prove.Sat.{problem} claim {statementSource st} {more}{left} {right} {limit}"
  let first : List Part := match behind with
    | none =>
      [{ name := "start", source := source "startProblem" "", problem := Sat.startProblem c st left right limit
         legs := fun _ => Sat.startLegs c left right limit }]
    | some b =>
      [{ name := "idle", source := s!"Matchmark.Prove.Sat.noneProblem claim {statementSource st} {b.leftBack} " ++
           s!"{b.rightBack} {limit}"
         problem := Sat.noneProblem c st b.leftBack b.rightBack limit },
       { name := "start", source := source "enterProblem" s!"{b.more} "
         problem := Sat.enterProblem c st b.more left right limit
         legs := fun _ => Sat.enterLegs c st b.more left right limit }]
  first ++
    [{ name := "round", source := source "roundProblem" "", problem := Sat.roundProblem c st left right limit
       legs := fun _ => Sat.roundLegs c st left right limit },
     { name := "finish", source := source "finishProblem" "", problem := Sat.finishProblem c st left right limit }]

/-- The proof from the steps in one file for each lemma. `families` says how many families each problem has. -/
def draft (c : Claim) (st : Statement) (at' : Meeting) (start : Input) (families : List Nat) : Draft :=
  let rooms := families.map Sat.depthFor
  let parts := parts c st at'
  let places := s!"{at'.left} {at'.right}"
  let statement := statementSource st
  let theorem' := match at'.behind with
    | none => s!"equivalent_of_rounds claim {statement} {places}"
    | some b =>
      s!"equivalent_of_rounds_behind_check claim {statement} {b.more} {places} {b.leftBack} {b.rightBack}"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.Round"]
    lemmas := String.join <| (parts.zip rooms).map fun (part, room) =>
      s!"load_steps {part.name} ({part.source}) {room} \"{part.name}.txt\"\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.{theorem'} {limitFor c} ({start.source}) (by decide +kernel)
    {" ".intercalate (rooms.map toString)}
    {" ".intercalate (parts.map fun part => s!"{part.name} (by decide +kernel)")} (by decide +kernel)" }

/-- What came of asking the solver about a statement. -/
inductive Attempt
  | proved (exported : FilePath)
  /-- the first problem without a contradiction, and the input that the solver names -/
  | refuted (name : String) (trial : Option Trial)
  | failed (reason : String)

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

/-- What the lemma with this name is about. -/
def about (name : String) : String := if name = "idle" then "run without a step" else name

/-- Asks the solver about each lemma, and tries the proof from its answers. -/
def attempt (w : Workshop) (st : Statement) (at' : Meeting) (start : Input) (seconds : Nat) :
    IO Attempt := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  let mut families := []
  for { name, problem, legs, .. } in parts w.claim st at' do
    let some problem := problem | return .failed s!"the {about name} has no clauses: a side does not get there"
    let legs := legs ()
    match ← Sat.solve w.dir (w.programs / "cadical") problem (← left) ((legs.map rowsFor).getD 32) with
    | .contradiction steps =>
      IO.FS.writeFile (w.dir / s!"{name}.txt") steps
      families := families ++ [problem.families.length]
    | .input rows => return .refuted name (legs.map (trialOf w.claim (name == "round") · rows))
    | .failed reason => return .failed reason
  match ← w.try (draft w.claim st at' start families) (← left) with
  | .ok exported => return .proved exported
  | .error reason => return .failed ("Lean did not get through the steps: " ++ (reason.takeWhile (· ≠ '\n')).toString)

/-- Why there is no proof if the solver refutes a statement. -/
def refuted (name : String) : String :=
  if name = "idle" then "the SAT solver found that the sides may not agree if there is no step to do"
  else s!"the SAT solver found that the statement may not hold for the {name}"

/-- The proof from this statement, or the first thing that stops it. -/
def proveWith (w : Workshop) (st : Statement) (at' : Meeting) (start : Input) (seconds : Nat) :
    IO (Except String FilePath) := do
  match ← attempt w st at' start seconds with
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
    match ← attempt w st (.of st left right) start (max 1 ((deadline - (← IO.monoMsNow)) / 1000)) with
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

/-- Finds the loops and the connecting statement, and looks for a proof with the solver. -/
def prove (w : Workshop) (seconds : Nat) : IO Outcome := do
  let (left, right) ← match loops w.claim with
    | .ok s => pure s
    | .error reason => return .notCovered reason
  let some start := MemoryDifferent.allowed w.claim | return .failed "the search found no input that counts"
  let st ← match Statement.find w.claim left right (only := fun _ => true) with
    | .ok st => pure st
    | .error reason => return .failed reason
  match (← refine w st left right start seconds).1 with
  | .ok exported => return .proved exported
  | .error reason => return .failed reason

/--
Looks for a proof of two loops in step in both ways. The proof with `simp` and `bv_omega` goes first, with half the
time: where both work, the search and the judge are done sooner with it. The solver also covers branches in the loop
and around it.
-/
def search (w : Workshop) (seconds : Nat) : IO Outcome := do
  let began ← IO.monoMsNow
  let first ← InStep.prove w (seconds / 2)
  if let .proved exported := first then return .proved exported
  let used := ((← IO.monoMsNow) - began) / 1000
  match first, ← prove w (seconds - used) with
  | _, .proved exported => return .proved exported
  | .failed one, .failed two =>
    -- both ways take the statement from the same test runs
    return .failed <| if one = s!"Loops in step: {two}." then one else s!"{one}\nLoops in step, with the SAT solver: {two}."
  | .failed one, _ => return .failed one
  | _, .failed two => return .failed s!"Loops in step, with the SAT solver: {two}."
  | _, other => return other

/-- Why these loops have no proof, for the answer `unknown`. -/
def reasonText (c : Claim) (outcome : Outcome) : String :=
  let why := match outcome with
    | .proved _ => ""
    | .failed why => why
    | .notCovered why => s!"Loops in step: {why}."
  match unmatched c with
  | some loops => s!"{loops}\n{why}"
  | none => why

end Matchmark.Prove.Rounds
