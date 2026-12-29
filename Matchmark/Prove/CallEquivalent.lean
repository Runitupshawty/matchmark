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
  /-- the solver's values show a difference that counts -/
  | different (e : Example)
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

/-! ## What is in the way -/

open RV32 Calls Sat

private def hex (w : Word) : String := s!"0x{w.toHex}"

/-- A pair of rows that has to hold the same, and what a reason says about it -/
structure Need where
  rows : Nat × Nat
  /-- at which call or whether at the end, and what is not shown there -/
  text : String

/-- What `walk` asks of the solver, in words, and the rows of the answers -/
structure Look where
  needs : List Need := []
  /-- the rows of the registers on the left after each call -/
  answers : List (List (Reg × Nat)) := []

/-- Follows one side like `Two.run`. If that is not possible, it says why. -/
private def follow (f : Calls.Function) (code : List Piece) (named : List (Word × Calls.Function)) (side : String) :
    Nat → Where → Two → Except String (Where × Two)
  | 0, _, _ => throw s!"The proof does not follow the {side} side for more than {CallDifferent.steps} instructions."
  | n + 1, .at pc back, t =>
    match Two.next f code named t pc back with
    | some (w, t) => follow f code named side n w t
    | none =>
      let place := s!"The proof does not get past the instruction at {hex pc} on the {side} side:"
      match (fetch code pc).map (·.decode) with
      | none => throw s!"{place} the claim has no code there."
      | some none => throw s!"{place} the processor model does not cover it."
      | some (some (.branch ..)) => throw s!"{place} proofs about code with calls cover no branches."
      | some (some (.load ..)) | some (some (.store ..)) =>
        throw <| s!"{place} its address is not known to be `sp` at the start plus a constant, " ++
          s!"a multiple of its size and in the {f.stack} bytes below that `sp`."
      | some (some .ret) => throw s!"{place} it is not known to return to the instruction behind the latest call."
      | some (some _) => throw s!"{place} the proof has no clauses for this calculation."
  | _, w, t => return (w, t)

/-- The conditions of a called function as needs. This does what `Two.demand` does. -/
private def demands (place : String) (g : Calls.Function) (t : Two) : Except String (List Need × Two) := do
  let mut needs : Array Need := #[]
  let mut rows := t.rows
  for (side, half) in [("left", t.own), ("right", t.other)] do
    for cond in g.assume do
      let text := s!"the condition {Show.condition cond} of {Show.named g} on the {side} side"
      let some (goal, next) := (testOf cond).bind (half.test rows) | throw s!"{place} the proof does not cover {text}."
      needs := needs.push ⟨goal, s!"{place} the proof does not show {text}."⟩
      rows := next
  return (needs.toList, { t with rows })

/-- Follows both sides like `walk`. If that is not possible, it says why. -/
private def look (c : Calls.Claim) (events : Nat) : Except String Look := do
  let name (i : Reg) := ClaimFile.regName i
  let namedLeft := c.calls.map fun f => (f.left, f)
  let namedRight := c.calls.map fun f => (f.right, f)
  let f := c.function
  if let part :: _ := f.memory then
    throw s!"Proofs do not cover memory that the compared function gets, such as the part at {name part.reg}."
  let mut found : Look := {}
  let mut p : Where := .at f.left []
  let mut q : Where := .at f.right []
  let mut t := begin f
  for k in [1:events + 1] do
    let (p', t') ← follow f c.left namedLeft "left" CallDifferent.steps p t
    let (q', t') ← follow f c.right namedRight "right" CallDifferent.steps q t'.swap
    t := t'.swap
    let same (place : String) (i : Reg) : Need :=
      ⟨(t.own.row i.toNat, t.other.row i.toNat), s!"{place} the proof does not show that {name i} is the same."⟩
    match p', q' with
    | .exit z, .exit z' =>
      let back (side : String) (h : Half) (z : Nat) : List Need :=
        ⟨(z, startRow f h.shift 1),
          s!"At the end the proof does not show that the {side} side returns to its caller."⟩ ::
          (kept.filter fun i => !isIn i f.results).map fun i => ⟨(h.row i.toNat, startRow f h.shift i.toNat),
            s!"At the end the proof does not show that {name i} on the {side} side is what it was at the start."⟩
      return { found with
        needs := found.needs ++ back "left" t.own z ++ back "right" t.other z' ++ f.results.map (same "At the end") }
    | .call g left, .call g' right =>
      let place := s!"At call {k}, of {Show.named g},"
      unless g = g' do throw s!"At call {k} the left side calls {Show.named g} and the right side {Show.named g'}."
      unless g.memory.isEmpty do throw s!"{place} the proof does not cover the memory that the function gets."
      let (needs, t') ← demands place g t
      t := t'
      for (side, half) in [("left", t.own), ("right", t.other)] do
        unless (half.depth f t.rows).any fun d => d + g.stack ≤ f.stack do
          throw <| s!"{place} `sp` on the {side} side is not known to be a multiple of 16 with {g.stack} bytes " ++
            s!"for the function in the {f.stack} bytes below `sp` at the start."
      found := { found with needs := found.needs ++ needs ++ (g.args ++ g.mayRead ++ [3#5, 4#5]).map (same place) }
      unless g.returns do return found
      let some after := t.call f g | throw s!"{place} the proof does not cover the call."
      let some p' := Where.comeBack namedLeft t.rows (t.own.row 1) left
        | throw s!"{place} the function is not known to return behind the call on the left side."
      let some q' := Where.comeBack namedRight t.rows (t.other.row 1) right
        | throw s!"{place} the function is not known to return behind the call on the right side."
      p := p'
      q := q'
      t := after
      found := { found with answers := found.answers ++ [changeable.map fun i => (i, after.own.row i.toNat)] }
    | _, _ => throw s!"After {k - 1} calls one side calls a function and the other side returns."
  throw s!"The proof does not follow more than {events} calls."

/-- An example with the values of the solver, on the stack and with the return address of `start` -/
private def exampleOf (c : Calls.Claim) (start : Example) (found : Look) (rows : Array Word) : Example :=
  let value (z : Nat) := rows.getD z 0#32
  { start with
    registers := (start.registers.filter fun (i, _) => i = 1#5 ∨ i = 2#5) ++
      (List.range 29).map fun i => (.ofNat 5 (i + 3), value (startRow c.function 0 (i + 3)))
    bytes := []
    replies := found.answers.map fun regs => { registers := regs.map fun (i, z) => (i, value z) } }

/-- What the solver is asked about a claim, and what a proof needs besides its answer -/
structure Question where
  start : Example
  /-- the most instructions between two calls -/
  n : Nat
  /-- how many times a side stops: at each call, and at the end if it returns -/
  events : Nat
  problem : Sat.Problem
  /-- the same question in words -/
  look : Look

/-- The question about a claim, or why there is none -/
def question (c : Calls.Claim) : Except String Question := do
  let some start := allowed c | throw "The search found no input that meets the conditions."
  let trial := (CallRuns.runs c start.input start.answer).left
  let events := match trial.stop with
    | .noReturn => trial.calls.length
    | _ => trial.calls.length + 1
  let look ← look c events
  let some problem := Sat.callProblem c CallDifferent.steps events
    | throw "The search for proofs does not cover this code."
  return { start, n := CallDifferent.steps, events, problem, look }

/-- What the solver's values say: a difference that counts, or what the proof does not show -/
def refuted (c : Calls.Claim) (q : Question) (rows : List Word) : Outcome :=
  let rows := rows.toArray
  let e := exampleOf c q.start q.look rows
  let shown := (CallRuns.compare c e.input e.answer).any (·.counts) && e.holds c
  if shown then .different e
  else match q.look.needs.find? fun need => rows.getD need.rows.1 0#32 != rows.getD need.rows.2 0#32 with
    | some need => .failed need.text
    | none => .failed "The solver's values do not fit the question."

/-- One more than the largest row in the needs and answers -/
def Question.width (q : Question) : Nat :=
  let rows := q.look.needs.flatMap (fun need => [need.rows.1, need.rows.2]) ++ q.look.answers.flatMap (·.map (·.2))
  rows.foldl max 64 + 1

/-- Looks for a proof for about this long at most. -/
def prove (w : Workshop) (c : Calls.Claim) (seconds : Nat) : IO Outcome := do
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  match question c with
  | .error reason => return .failed reason
  | .ok q =>
    match ← Sat.solve w.dir (w.programs / "cadical") q.problem (← left) q.width with
    | .failed reason => return .failed reason
    | .input rows => return refuted c q rows
    | .contradiction steps =>
      match ← w.trySteps steps (draft q.start q.n q.events q.problem.families.length) (← left) with
      | .ok exported => return .proved exported
      | .error reason => return .failed reason

end Matchmark.Prove.CallEquivalent
