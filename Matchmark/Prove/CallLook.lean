/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallDifferent
import Matchmark.Prove.Sat.CallProblem

/-!
# Which ways a proof about code with calls follows, and what it asks

`look` follows both sides of a claim like `walk` in `Matchmark/Prove/Sat/CallWalk.lean` does. At each branch it decides
which ways the proof follows, and notes that in a plan: the ways that a trial run takes. It also puts what the solver
has to show into words, so that a proof that fails has a reason.

Nothing here is trusted, and a proof does not depend on it: a wrong plan only leads to a proof that fails.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallLook

open RV32 Calls Sat

private def hex (w : Word) : String := s!"0x{w.toHex}"

/-- A pair of rows that has to hold the same, and what a reason says about it -/
structure Need where
  rows : Nat × Nat
  /-- at which call or whether at the end, and what is not shown there -/
  text : String
  /-- the literal that is true in the runs in which this counts; none if it counts in all -/
  guard : Option Lit := none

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

/-- How a way through both sides ends -/
inductive Ending
  /-- at the end of both sides, or at a call that does not return -/
  | through
  /-- at a branch whose other way every trial run takes. The solver has to show that no run comes here. -/
  | cut
  /-- where the sides do not do the same, in words. The solver has to show that no run comes here. -/
  | apart (text : String)

/-- One way through both sides, with the rows of the input and the answers -/
structure Route where
  /-- the literal that is true in the runs that take this way; none if all do -/
  guard : Option Lit
  answers : List Reached
  bytes : List Seen
  ending : Ending

/-- What `walk` asks of the solver, in words, and what the walk needs -/
structure Look where
  needs : Array Need := #[]
  routes : Array Route := #[]
  plan : Array Follow := #[]
  /-- how many times a side stops on one way at most: at each call, at each branch and at the end -/
  events : Nat := 0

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

/--
Follows one side like `Two.run`, and counts the branches that it passes. If it cannot get to a call, to the end or to a
branch, it says why.
-/
private def follow (f : Calls.Function) (code : List Piece) (named : List (Word × Calls.Function)) (side : String)
    (passed : Nat) : Nat → Where → Two → Except String (Where × Two × Nat)
  | 0, _, _ => throw s!"The proof does not follow the {side} side for more than {CallDifferent.steps} instructions."
  | n + 1, .at pc back, t =>
    let instruction := (fetch code pc).map fun i => (callOffset i, i.decode)
    let branch := instruction matches some (none, some (.branch ..))
    match Two.next f code named t pc back with
    | some (w, t) => follow f code named side (if branch then passed + 1 else passed) n w t
    | none =>
      if branch then return (.at pc back, t, passed) else
      let place := s!"The proof does not get past the instruction at {hex pc} on the {side} side:"
      match instruction.map (·.2) with
      | none => throw s!"{place} the claim has no code there."
      | some none => throw s!"{place} the processor model does not cover it."
      | some (some (.load op _ reg offset)) => throw s!"{place} {accessText f t reg offset op.size false}"
      | some (some (.store op reg _ offset)) => throw s!"{place} {accessText f t reg offset op.size true}"
      | some (some .ret) => throw s!"{place} it is not known to return to the instruction behind the latest call."
      | some (some _) => throw s!"{place} the proof has no clauses for this calculation."
  | _, w, t => return (w, t, passed)

/-- The conditions of a called function as needs. This does what `Two.demand` does. -/
private def demands (place : String) (f g : Calls.Function) (t : Two) : Except String (List Need × Two) := do
  let mut needs : Array Need := #[]
  let mut rows := t.rows
  for (side, half) in [("left", t.own), ("right", t.other)] do
    let start := rows
    for cond in g.assume do
      let text := s!"the condition {Show.condition cond} of {Show.named g} on the {side} side"
      if aboutParts cond then
        unless half.keepsApart f start cond do throw s!"{place} the proof does not show {text}."
        continue
      let some (goal, next) := (testOf cond).bind (half.test rows) | throw s!"{place} the proof does not cover {text}."
      needs := needs.push { rows := goal, text := s!"{place} the proof does not show {text}." }
      rows := next
  return (needs.toList, { t with rows })

/-- The memory that has to hold the same, as needs. This does what `Two.needs` does. -/
private def sameMemory (place : String) (f : Calls.Function) (t : Two) (ranges : List (Tie × String)) :
    Except String (List Need) := do
  let mut needs : Array Need := #[]
  for (tie, name) in ranges do
    let text := s!"{place} the proof does not show that both sides have the same in {name}."
    let some goals := t.agree f [tie] | throw text
    needs := needs ++ (goals.map fun rows => { rows := rows, text := text }).toArray
  -- bytes that are perhaps outside of the stacks, where every function can read them
  for (k, _) in t.own.cells ++ t.other.cells do
    unless k / 2 ^ 32 = 2 do
      let text := s!"{place} the proof does not show that both sides have the same in {bytesText k 1}."
      let some z := t.own.cell k | throw text
      let some z' := t.other.cell k | throw text
      needs := needs.push { rows := (z, z'), text }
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

/-! ## The ways -/

/-- What a trial run does at the branches that it still has before it -/
structure Trail where
  left : List Bool
  right : List Bool
  /-- whether the left run and the right run were stopped because they took too long -/
  late : Bool × Bool

/-- The trial runs of both sides with this input and these answers -/
def Trail.of (c : Calls.Claim) (input : CallRuns.Input) (answers : Nat → CallRuns.Answer) : Trail :=
  let both := CallRuns.runs c input answers CallDifferent.steps
  { left := both.left.branches, right := both.right.branches
    late := (both.left.stop matches .late, both.right.stop matches .late) }

private def Trail.rest (x : Trail) (right : Bool) : List Bool := if right then x.right else x.left

/-- The run behind the next `n` branches of one side -/
private def Trail.pass (x : Trail) (right : Bool) (n : Nat) : Trail :=
  if right then { x with right := x.right.drop n } else { x with left := x.left.drop n }

/-- A way up to here -/
private structure Path where
  way : Way := {}
  /-- how many times a side stopped -/
  events : Nat := 0
  calls : Nat := 0
  answers : List Reached := []
  bytes : List Seen := []
  /-- the trial runs that take this way -/
  trails : List Trail
  /-- each branch that the way passes without being known, with its side, and how many times -/
  passes : List ((Bool × Word) × Nat) := []

private def Path.route (x : Path) (ending : Ending) : Route :=
  { guard := x.way.guard, answers := x.answers, bytes := x.bytes, ending }

/-- The most times that a way passes one branch that goes on differently in other runs -/
def mostRounds : Nat := 128

/-- The most calls on one way -/
def mostCalls : Nat := 1000

/-- The most ways through both sides -/
def mostRoutes : Nat := 2000

private abbrev Looking := StateT Look (Except String)

/-- Notes the end of a way. -/
private def ends (route : Route) : Looking Unit := do
  modify fun s => { s with routes := s.routes.push route }
  if (← get).routes.size > mostRoutes then
    throw s!"The proof does not follow more than {mostRoutes} ways through the code."

/-- What an option holds, or this reason -/
private def orElseSay {α : Type} (reason : String) : Option α → Looking α
  | some x => pure x
  | none => throw reason

/-- Both sides at a call or at the end. This does what `Two.event` does. If both go on, it says from where. -/
private def meeting (c : Calls.Claim) (t : Two) (x : Path) (goals : List (Nat × Nat)) (p q : Where) :
    Looking (List (Nat × Nat) × Paths × Option (Where × Where × Two × Path)) := do
  let name (i : Reg) := ClaimFile.regName i
  let f := c.function
  let guard := x.way.guard
  let k := x.calls + 1
  let need (needs : List Need) : Looking Unit :=
    modify fun s => { s with needs := s.needs ++ (needs.map ({ · with guard })).toArray }
  let same (place : String) (i : Reg) : Need :=
    { rows := (t.own.row i.toNat, t.other.row i.toNat)
      text := s!"{place} the proof does not show that {name i} is the same." }
  let apart (text : String) := do
    ends (x.route (.apart text))
    let r ← orElseSay text (t.rows.never x.way goals [])
    return (r.goals, r.rows, none)
  match p, q with
  | .exit z, .exit z' =>
    let place := "At the end"
    let back (side : String) (h : Half) (z : Nat) : List Need :=
      { rows := (z, startRow f h.shift 1)
        text := s!"{place} the proof does not show that the {side} side returns to its caller." } ::
        (kept.filter fun i => !isIn i f.results).map fun i =>
          { rows := (h.row i.toNat, startRow f h.shift i.toNat)
            text := s!"{place} the proof does not show that {name i} on the {side} side is what it was at the start." }
    need (← sameMemory place f t ((finals f).map fun tie => (tie, bytesText tie.own tie.size)))
    need (back "left" t.own z ++ back "right" t.other z' ++ f.results.map (same place))
    ends (x.route .through)
    let (goals, rows) ← orElseSay "The proof does not cover the end." <| (t.needs f (finals f)).bind fun bytes =>
      t.rows.under guard (bytes ++ t.returned f z z') goals
    return (goals, rows, none)
  | .call g left, .call g' right =>
    unless g = g' do
      return ← apart s!"At call {k} the left side calls {Show.named g} and the right side {Show.named g'}."
    let place := s!"At call {k}, of {Show.named g},"
    let uncovered := s!"{place} the proof does not cover the call."
    let (needs, _) ← demands place f g t
    let (conditions, t) ← orElseSay uncovered (t.demand f g.assume)
    for (side, half) in [("left", t.own), ("right", t.other)] do
      unless (half.depth f t.rows).any fun d => d + g.stack ≤ f.stack do
        throw <| s!"{place} `sp` on the {side} side is not known to be a multiple of 16 with {g.stack} bytes " ++
          s!"for the function in the {f.stack} bytes below `sp` at the start."
    let depth (h : Half) := (h.depth f t.rows).getD 0
    let (parts, memory) ← partsAt place f g t (depth t.own) (depth t.other)
    need (needs ++ (g.args ++ g.mayRead ++ [3#5, 4#5]).map (same place) ++ memory)
    let (bytes, after) ← orElseSay uncovered (t.call f g)
    let (goals, rows) ← orElseSay uncovered <|
      after.rows.under guard (bytes ++ (conditions ++ t.asked g)) goals
    unless g.returns do
      ends (x.route .through)
      return (goals, rows, none)
    let behind (side : String) := s!"{place} the function is not known to return behind the call on the {side} side."
    let p ← orElseSay (behind "left") <| Where.comeBack (c.calls.map fun f => (f.left, f)) t.rows (t.own.row 1) left
    let q ← orElseSay (behind "right") <|
      Where.comeBack (c.calls.map fun f => (f.right, f)) t.rows (t.other.row 1) right
    if k ≥ mostCalls then throw s!"The proof does not follow more than {mostCalls} calls."
    let answers := x.answers ++ [⟨changeable.map fun i => (i, after.own.row i.toNat), parts⟩]
    return (goals, rows, some (p, q, { after with rows }, { x with calls := k, answers }))
  | .call g _, _ => apart s!"After {k - 1} calls the left side calls {Show.named g} and the right side returns."
  | _, .call g _ => apart s!"After {k - 1} calls the left side returns and the right side calls {Show.named g}."
  | _, _ => throw s!"After {k - 1} calls the proof does not know where a side is."

/--
Follows both sides like `walk`, and decides at each branch which ways the proof follows: those that a trial run takes.
The side that goes on is the first of `p` and `q`, and the first of the two in `t`. `right` says which side it is.
-/
private partial def explore (c : Calls.Claim) (right : Bool) (p q : Where) (t : Two) (x : Path)
    (goals : List (Nat × Nat)) : Looking (List (Nat × Nat) × Paths) := do
  let (side, code, named) := if right then ("right", c.right, c.calls.map fun f => (f.right, f))
    else ("left", c.left, c.calls.map fun f => (f.left, f))
  let (p, t', passed) ← follow c.function code named side 0 CallDifferent.steps p t
  let x := { x with
    events := x.events + 1
    bytes := seen x.calls (!right) t.other t'.other ++ x.bytes
    trails := if passed = 0 then x.trails else x.trails.map (·.pass right passed) }
  let t := t'
  modify fun s => { s with events := max s.events x.events }
  match p with
  | .at pc back =>
    let place := s!"the branch at {hex pc} on the {side} side"
    let some i := fetch code pc | throw s!"The claim has no code at {hex pc}."
    let some (.branch cond a b offset) := i.decode | throw s!"There is no branch at {hex pc}."
    let some (l, rows) := t.rows.condition t.own.place cond a b
      | throw s!"The proof has no clauses for the comparison of {place}."
    let t := { t with rows }
    let to (taken : Bool) := Where.goTo named (if taken then pc + offset else pc + .ofNat 32 i.size) back
    let next (taken : Bool) := (x.trails.filter fun s => (s.rest right).head? = some taken).map (·.pass right 1)
    match x.way.says l with
    | some taken => explore c right (to taken) q t { x with trails := next taken } goals
    | none =>
      let rounds := (x.passes.lookup (right, pc)).getD 0 + 1
      let loop (often : String) := s!"A run passes {place} {often}. A proof follows each round of a loop with calls, " ++
        "and nothing limits the rounds of this one: how many there are depends on the input or on what the called " ++
        "functions answer."
      if rounds > mostRounds then throw (loop s!"more than {mostRounds} times")
      let (yes, no) := (next true, next false)
      if yes.isEmpty && no.isEmpty && x.trails.any fun s => if right then s.late.2 else s.late.1 then
        throw (loop s!"{rounds} times and is not at its end after {CallDifferent.steps} instructions")
      let follow : Follow := match yes, no with
        | _ :: _, [] => .yes
        | [], _ :: _ => .no
        | _, _ => .both
      modify fun s => { s with plan := s.plan.push follow }
      let x := { x with passes := ((right, pc), rounds) :: x.passes.filter (·.1 != (right, pc)) }
      let way (t : Two) (l : Lit) (taken go : Bool) (goals : List (Nat × Nat)) :
          Looking (List (Nat × Nat) × Paths) := do
        let (way, rows) := t.rows.narrow x.way l
        let x := { x with way, trails := if taken then yes else no }
        if go then explore c right (to taken) q { t with rows } x goals
        else
          ends (x.route .cut)
          let r ← orElseSay s!"The proof does not cover {place}." (rows.never way goals [])
          return (r.goals, r.rows)
      let (goals, rows) ← way t l true (follow != .no) goals
      way { t with rows } l.flip false (follow != .yes) goals
  | _ =>
    if !right then explore c true q p t.swap x goals
    else match ← meeting c t.swap x goals q p with
      | (goals, rows, none) => return (goals, rows)
      | (goals, _, some (p, q, t, x)) => explore c false p q t x goals

/-- What a proof along the ways of these trial runs asks of the solver, or why there is none. -/
def look (c : Calls.Claim) (trails : List Trail) : Except String Look := do
  let f := c.function
  for p in f.memory do
    unless p.reg = 2#5 || shared f p.reg.toNat do
      let name := ClaimFile.regName p.reg
      throw <| s!"{Show.named f} gets memory at {name}, and nothing says that {name} is the same on both " ++
        "sides at the start: it is not in `arguments` or `mayRead`."
  let (_, found) ← (explore c false (.at f.left []) (.at f.right []) (begin f) { trails } []).run {}
  return found

end Matchmark.Prove.CallLook
