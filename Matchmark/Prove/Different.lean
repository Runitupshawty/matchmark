/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.MemoryDifferent
import Matchmark.Prove.Workshop

/-!
# Looking for an input on which the two pieces of code disagree

Runs both sides on as many inputs as the time allows. An input that shows a difference is then
proved to show it. If there is none, the inputs with the longest runs say how long the code can take.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Different

open RV32
open Fast (Values Side get step written reads)
open Search (Outcome Reached Trials)
open System (FilePath)

/-- The registers whose values before the code can matter for the `wanted` ones after it. -/
private def neededFor (wanted : List Reg) (code : List Instr) : List Reg :=
  code.foldr (init := wanted) fun i needed =>
    if written i ∈ needed then (needed.filter (· ≠ written i) ++ reads i).eraseDups else needed

/-- A claim, prepared for trying many inputs. -/
private structure Question where
  claim : Claim
  left : Side
  right : Side
  /-- the compared registers that either side writes; the others cannot differ -/
  watched : List Reg
  /-- the registers whose first values can matter -/
  sources : List Reg

private def Question.of (c : Claim) : Question :=
  let left := Side.of c.left
  let right := Side.of c.right
  let watched := Fast.watched c left right
  -- the return address counts even if the claim lets `ra` differ
  let wanted := if (left.reachable ++ right.reachable).any (written · = 1#5) then 1#5 :: watched else watched
  let sources := match left.straight, right.straight with
    | some l, some r => neededFor wanted l ++ neededFor wanted r
    -- one way through the code may write a register that another way leaves as it was
    | _, _ => (left.reachable ++ right.reachable).flatMap reads ++ wanted
  { claim := c, left, right, watched, sources := sources.eraseDups.filter (· ≠ 0#5) }

/-- Compares the registers after the two sides, which took so many steps. -/
private def Question.compare (q : Question) (a b : Values) (left right : Nat) : Outcome :=
  let x := get a 1#5
  let y := get b 1#5
  if (x ^^^ y) &&& 0xfffffffe#32 = 0#32 && q.watched.all fun reg => get a reg = get b reg then
    .same left right
  else if (x ||| y) &&& 2#32 = 0#32 then .difference
  else .nothing

private def Question.trace (q : Question) (limit : Nat) (input : Values) (reached : Reached) :
    Outcome × Reached :=
  let counts := q.claim.assume.all fun
    | .eq reg value => get input reg = value
    | .below reg value => (get input reg).toNat < value.toNat
    | .multipleOf reg n => (get input reg).toNat % n = 0
    | c@(.signed ..) => decide (c.Holds (fun r => get input r))
    | .apart a b => decide ((Cond.apart a b).Holds (fun r => get input r))
  if !counts then (.nothing, reached)
  else
    let (first, second) := reached
    match q.left.straight, q.right.straight with
    -- all runs are equally long, so nobody needs the number of steps
    | some left, some right =>
      (q.compare (left.foldl step input) (right.foldl step input) 0 0,
        (first.setIfInBounds 0 true, second.setIfInBounds 0 true))
    | _, _ =>
      match q.left.trace limit input {} first with
      | (.late _, first) => (.late, (first, second))
      | (.outside _, first) => (.outside, (first, second))
      | (.returned a _ m, first) =>
        match q.right.trace limit input {} second with
        | (.late _, second) => (.late, (first, second))
        | (.outside _, second) => (.outside, (first, second))
        | (.returned b _ n, second) => (q.compare a b m n, (first, second))

private def Question.outcome (q : Question) (limit : Nat) (input : Values) : Outcome :=
  (q.trace limit input (#[], #[])).1

/-- The number of steps of the side that takes longer, if both return. -/
private def Question.steps (q : Question) (limit : Nat) (input : Values) : Option Nat := do
  let .returned _ _ a := q.left.run limit input | none
  let .returned _ _ b := q.right.run limit input | none
  return max a b

private def Question.searchQuestion (q : Question) (start : Values) : Search.Question :=
  let conditions := q.claim.assume
  let fixed := conditions.filterMap fun
    | .eq reg _ => some reg
    | .below .. | .multipleOf .. | .signed .. | .apart .. => none
  let steps := (Array.range 32).map fun i => multipleOf conditions (.ofNat 5 i)
  { candidates := Fast.numbers q.claim q.left q.right start
    sources := q.sources.map (·.toNat)
    ranges := (q.sources.filter (· ∉ fixed)).map fun reg => (reg.toNat, limitOf conditions reg)
    multipleOf := fun i => steps[i]!
    inRange := fun i => inRange conditions (.ofNat 5 i)
    outcome := q.trace
    blank := (.replicate q.claim.left.length false, .replicate q.claim.right.length false)
    steps := q.steps
    straight := q.left.straight.isSome && q.right.straight.isSome }

/--
An input that shows a difference and is easier to read than this one, or the same one. `none` if
this one does not show a difference, not even with a return address that is a multiple of four.
-/
def simplify (c : Claim) (input : Input) : Option Input := do
  if !c.memory.isEmpty then return ← MemoryDifferent.simplify c input
  let q := Question.of c
  let given := Fast.valuesOf input
  let values ← [given, given.set! 1 (get given 1#5 &&& 0xfffffffc#32)].find? fun v =>
    q.outcome searchStepLimit v matches .difference
  return { registers := Fast.registersOf (← (q.searchQuestion values).simplify values) }

/-- What the runs without a difference came to, for people. -/
def text (t : Trials Input) : String :=
  let more :=
    (if t.late = 0 then [] else [s!"in {t.late} a side did not return within {searchStepLimit} steps"]) ++
    (if t.outside = 0 then [] else [s!"in {t.outside} a side used memory that the claim does not let it use"])
  s!"In {t.same} trial runs both sides gave the same results" ++ String.join (more.map (", and " ++ ·)) ++ "."

/-- Tries inputs for about this long, or until one shows a difference. -/
def find (c : Claim) (milliseconds : Nat) : IO (Trials Input) := do
  let .ok start := Input.meeting c.assume | return {}
  if !c.memory.isEmpty then return ← MemoryDifferent.find c start milliseconds
  let values := Fast.valuesOf start
  let q := Question.of c
  let t ← (q.searchQuestion values).find values milliseconds
  let t := { t with reached := (q.left.reached t.reached.1, q.right.reached t.reached.2) }
  return t.map fun values => { registers := Fast.registersOf values }

/-- Proves that this input shows a difference. -/
def prove (w : Workshop) (input : Input) (seconds : Nat) : IO (Except String FilePath) := do
  let some (steps, place) := MemoryDifferent.ends w.claim input searchStepLimit
    | return .error s!"a side does not return within {searchStepLimit} steps"
  unless shows w.claim input.state steps place do
    return .error "this input does not show a difference"
  let place := place.elim "none" fun address => s!"(some {Challenge.word address})"
  w.try (seconds := seconds) {
    verdict := .different
    imports := ["Matchmark.Prove.Run"]
    proof :=
s!"  exact Matchmark.Prove.different_of_shows (s := {input.source}) (n := {steps}) (place := {place})
    (by decide +kernel)" }

end Matchmark.Prove.Different
