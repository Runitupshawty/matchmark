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

/-- What a call can change, as far as the proof knows it -/
structure Reached where
  /-- the rows of the registers on the left after the call -/
  registers : List (Reg × Nat)
  /-- where the parts are that the function gets -/
  parts : List Spot

/-- A byte of memory that both sides know as the same number -/
structure Seen where
  /-- how many calls were before -/
  calls : Nat
  /-- whether the key is the one of the right side -/
  right : Bool
  key : Nat
  row : Nat

/-- What `walk` asks of the solver, in words, and the rows of the input and the answers -/
structure Look where
  needs : List Need := []
  answers : List Reached := []
  bytes : List Seen := []

/-- The bytes at a key, in words. The register is the one at the start. -/
private def bytesText (k n : Nat) : String :=
  s!"the {Show.part ⟨.ofNat 5 (k / 2 ^ 32), .ofNat 32 k, n, .read⟩} at the start"

/-- Why the proof does not follow a load or a store. -/
private def accessText (f : Calls.Function) (t : Two) (reg : Reg) (offset : Word) (size : Nat) (store : Bool) : String :=
  match t.own.key f t.rows reg offset with
  | none => "its address is not known to be a register at the start plus a constant."
  | some k =>
    let use := if store then "store to" else "load"
    if size ≠ 1 && !wholeKey f k size then
      s!"it uses {bytesText k size}, and this address is not known to be a multiple of {size}."
    else s!"it would {use} {bytesText k size}. These are not in the {f.stack} bytes below `sp` at the start, and not " ++
      s!"in memory that {Show.named f} gets for this."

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
      | some (some (.load op _ reg offset)) => throw s!"{place} {accessText f t reg offset op.size false}"
      | some (some (.store op reg _ offset)) => throw s!"{place} {accessText f t reg offset op.size true}"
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

/-- The memory that has to hold the same, as needs. This does what `Two.needs` does. -/
private def sameMemory (place : String) (f : Calls.Function) (t : Two) (ranges : List (Tie × String)) :
    Except String (List Need) := do
  let mut needs : Array Need := #[]
  for (tie, name) in ranges do
    let text := s!"{place} the proof does not show that both sides have the same in {name}."
    let some goals := t.agree f [tie] | throw text
    needs := needs ++ (goals.map fun rows => ⟨rows, text⟩).toArray
  -- bytes that are perhaps outside of the stacks, where every function can read them
  for (k, _) in t.own.cells ++ t.other.cells do
    unless k / 2 ^ 32 = 2 do
      let text := s!"{place} the proof does not show that both sides have the same in {bytesText k 1}."
      let some z := t.own.cell k | throw text
      let some z' := t.other.cell k | throw text
      needs := needs.push ⟨(z, z'), text⟩
  return needs.toList

/-- Where the parts are that a called function gets, and what has to hold the same in them. -/
private def partsAt (place : String) (f g : Calls.Function) (t : Two) (d d' : Nat) :
    Except String (List Spot × List Need) := do
  let name (p : Calls.Memory) := s!"the {Show.part ⟨p.reg, p.offset, p.size, .read⟩}"
  let mut spots : Array (Spot × Calls.Memory) := #[]
  for p in g.memory do
    let some x := t.spot f d d' p
      | throw <| s!"{place} the proof does not show that {name p} are in the stack frame on both sides, or in the same " ++
          s!"memory that {Show.named f} gets."
    for (y, q) in spots do
      unless x.fits f y && y.fits f x do
        throw s!"{place} the proof does not show whether {name q} and {name p} share a byte."
    spots := spots.push (x, p)
  let read := spots.toList.filter (·.1.use ≠ .fill)
  let needs ← sameMemory place f t (read.map fun (x, p) => (x.toTie, name p))
  return (spots.toList.map (·.1), needs)

/-- The bytes that got a row while the other side ran. Only a byte that is the same on both sides gets one then. -/
private def seen (calls : Nat) (right : Bool) (before after : Half) : List Seen :=
  (after.cells.take (after.cells.length - before.cells.length)).filterMap fun (key, z) =>
    z.map fun row => { calls, right, key, row }

/-- Follows both sides like `walk`. If that is not possible, it says why. -/
private def look (c : Calls.Claim) (events : Nat) : Except String Look := do
  let name (i : Reg) := ClaimFile.regName i
  let namedLeft := c.calls.map fun f => (f.left, f)
  let namedRight := c.calls.map fun f => (f.right, f)
  let f := c.function
  for p in f.memory do
    unless p.reg = 2#5 || shared f p.reg.toNat do
      throw <| s!"{Show.named f} gets memory at {name p.reg}, and nothing says that {name p.reg} is the same on both " ++
        "sides at the start: it is not in `arguments` or `mayRead`."
  let mut found : Look := {}
  let mut p : Where := .at f.left []
  let mut q : Where := .at f.right []
  let mut t := begin f
  for k in [1:events + 1] do
    let (p', t') ← follow f c.left namedLeft "left" CallDifferent.steps p t
    found := { found with bytes := seen (k - 1) true t.other t'.other ++ found.bytes }
    t := t'.swap
    let (q', t') ← follow f c.right namedRight "right" CallDifferent.steps q t
    found := { found with bytes := seen (k - 1) false t.other t'.other ++ found.bytes }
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
      let memory ← sameMemory "At the end" f t ((finals f).map fun tie => (tie, bytesText tie.own tie.size))
      return { found with
        needs := found.needs ++ memory ++ back "left" t.own z ++ back "right" t.other z' ++ f.results.map (same "At the end") }
    | .call g left, .call g' right =>
      let place := s!"At call {k}, of {Show.named g},"
      unless g = g' do throw s!"At call {k} the left side calls {Show.named g} and the right side {Show.named g'}."
      let (needs, t') ← demands place g t
      t := t'
      for (side, half) in [("left", t.own), ("right", t.other)] do
        unless (half.depth f t.rows).any fun d => d + g.stack ≤ f.stack do
          throw <| s!"{place} `sp` on the {side} side is not known to be a multiple of 16 with {g.stack} bytes " ++
            s!"for the function in the {f.stack} bytes below `sp` at the start."
      let depth (h : Half) := (h.depth f t.rows).getD 0
      let (parts, memory) ← partsAt place f g t (depth t.own) (depth t.other)
      found := { found with
        needs := found.needs ++ needs ++ (g.args ++ g.mayRead ++ [3#5, 4#5]).map (same place) ++ memory }
      unless g.returns do return found
      let some (_, after) := t.call f g | throw s!"{place} the proof does not cover the call."
      let some p' := Where.comeBack namedLeft t.rows (t.own.row 1) left
        | throw s!"{place} the function is not known to return behind the call on the left side."
      let some q' := Where.comeBack namedRight t.rows (t.other.row 1) right
        | throw s!"{place} the function is not known to return behind the call on the right side."
      p := p'
      q := q'
      t := after
      found := { found with answers := found.answers ++ [⟨changeable.map fun i => (i, after.own.row i.toNat), parts⟩] }
    | _, _ => throw s!"After {k - 1} calls one side calls a function and the other side returns."
  throw s!"The proof does not follow more than {events} calls."

/-- An example with the values of the solver, on the stack and with the return address of `start` -/
private def exampleOf (c : Calls.Claim) (start : Example) (found : Look) (rows : Array Word) : Example := Id.run do
  let value (z : Nat) := rows.getD z 0#32
  let registers := (start.registers.filter fun (i, _) => i = 1#5 ∨ i = 2#5) ++
    (List.range 29).map fun i => (.ofNat 5 (i + 3), value (startRow c.function 0 (i + 3)))
  let mut bytes : List (Word × BitVec 8) := []
  let mut replies : Array CallRuns.Reply := (found.answers.map fun reached =>
    { registers := reached.registers.map fun (i, z) => (i, value z) : CallRuns.Reply }).toArray
  for b in found.bytes do
    let address := (registers.lookup (.ofNat 5 (b.key / 2 ^ 32))).getD 0#32 + .ofNat 32 b.key
    let number := (value b.row).setWidth 8
    -- the latest call that wrote to the byte, and where it is in the part
    let place (x : Spot) : Option Nat :=
      let first := if b.right then x.other else x.own
      if x.use ≠ .read ∧ x.use ≠ .scratch ∧ first / 2 ^ 32 = b.key / 2 ^ 32 ∧ keyFrom first b.key < x.size then
        some (keyFrom first b.key)
      else none
    let writes := (found.answers.take b.calls).zipIdx.reverse.findSome? fun (reached, k) =>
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
  let rows := q.look.needs.flatMap (fun need => [need.rows.1, need.rows.2]) ++
    q.look.answers.flatMap (·.registers.map (·.2)) ++ q.look.bytes.map (·.row)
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
