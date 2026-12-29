/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Run

/-! Processor-independent search over arrays of 32-bit values. -/
set_option autoImplicit false
namespace Matchmark.Prove.Search
abbrev Values := Array (BitVec 32)
/-- What the two sides do for one input. -/
inductive Outcome where
  /-- Both return to a multiple of four, but not to the same place or not with the same results. -/
  | difference
  /-- Both return to the same place with the same results, after so many steps. -/
  | same (left right : Nat)
  /-- A side does not return within the limit on steps. -/
  | late
  /-- A side loads or stores where the claim does not let it. -/
  | outside
  /-- A condition does not hold, or there is a difference but a return address is not a multiple of four. -/
  | nothing

/-- What the search needs from a processor. -/
structure Question where
  candidates : List (BitVec 32)
  sources : List Nat
  ranges : List (Nat × Nat)
  /-- what the value in a place has to be a multiple of -/
  multipleOf : Nat → Nat := fun _ => 1
  /-- the value to try in a place instead of this one, because of the other conditions about that place alone -/
  inRange : Nat → BitVec 32 → BitVec 32 := fun _ v => v
  outcome : Nat → Values → Outcome
  steps : Nat → Values → Option Nat
  straight : Bool

/-- Goes through inputs until `shows` holds for one, nothing new is left to try or the time is up. -/
def Question.search (q : Question) (start : Values) (deadline : Nat)
    (shows : Values → IO Bool) : IO (Option Values) := do
  if ← shows start then return start
  let fit (i : Nat) (v : BitVec 32) : BitVec 32 :=
    let step := q.multipleOf i
    let v := q.inRange i v
    if step = 1 then v else .ofNat 32 (v.toNat - v.toNat % step)
  let values := q.sources.map fun i =>
    let fitted := q.candidates.map (fit i)
    (i, (if fitted == q.candidates then q.candidates else fitted.eraseDups).toArray)
  -- one register at a time
  for k in [:q.candidates.length] do
    if deadline < (← IO.monoMsNow) then return none
    for (i, values) in values do
      if deadline < (← IO.monoMsNow) then return none
      if let some v := values[k]? then
        let input := start.set! i v
        if ← shows input then return input
  -- two registers with related values
  for k in [:q.candidates.length] do
    if deadline < (← IO.monoMsNow) then return none
    for (i, values) in values do
      if let some v := values[k]? then
        for j in q.sources do
          if i ≠ j then
            for w in [v, v + 1, v - 1, ~~~v, -v] do
              let input := (start.set! i v).set! j (fit j w)
              if ← shows input then return input
  -- random values in all registers that meet the conditions about a single one
  let ranges := q.ranges
  if ranges.isEmpty then return none
  let mut seed : UInt64 := 0x123456789abcdef
  while (← IO.monoMsNow) < deadline do
    let mut input := start
    for (i, limit) in ranges do
      seed := seed ^^^ (seed <<< 13)
      seed := seed ^^^ (seed >>> 7)
      seed := seed ^^^ (seed <<< 17)
      let bits := if seed &&& 1 == 0 then ((seed >>> 1).toNat % 33) else 32
      let bound := min limit (2 ^ bits)
      input := input.set! i (fit i (BitVec.ofNat 32 ((seed >>> 32).toNat % bound)))
    if ← shows input then return input
  return none


/-- Make a showing input smaller, without making its runs much longer. -/
def Question.simplify (q : Question) (input : Values) : Option Values := do
  unless q.outcome searchStepLimit input matches .difference do none
  let limit := max 256 (← q.steps searchStepLimit input)
  return (List.range input.size).foldl (init := input) fun values i =>
    let value := values[i]!
    let options := [0#32, 1#32, 2#32] ++ (List.range 32).reverse.map fun n => value >>> n <<< n
    match options.find? fun v => v.toNat < value.toNat &&
        q.outcome limit (values.set! i v) matches .difference with
    | some v => values.set! i v
    | none => values

/-- What came out of trying inputs. -/
structure Trials (α : Type) where
  /-- an input that shows a difference -/
  input : Option α := none
  /-- the number of runs in which both sides gave the same results -/
  same : Nat := 0
  /-- the number of runs in which a side did not return within the limit on steps -/
  late : Nat := 0
  /-- the input of one of these runs -/
  lateInput : Option α := none
  /-- the number of runs in which a side loads or stores where the claim does not let it -/
  outside : Nat := 0
  /-- the input of one of these runs -/
  outsideInput : Option α := none
  /--
  Of the inputs with the same results, one for which the left side takes the most steps, and one for the
  right side. There are none if neither side has a branch or a jump.
  -/
  longest : List α := []

/-- Two searches together. Both go through the same inputs from the start, one of them further. -/
def Trials.or {α : Type} [BEq α] (a b : Trials α) : Trials α where
  input := a.input <|> b.input
  same := max a.same b.same
  late := max a.late b.late
  lateInput := a.lateInput <|> b.lateInput
  outside := max a.outside b.outside
  outsideInput := a.outsideInput <|> b.outsideInput
  longest := (a.longest ++ b.longest).eraseDups

/-- The same with every input written in another way. -/
def Trials.map {α β : Type} [BEq β] (t : Trials α) (f : α → β) : Trials β :=
  { t with
    input := t.input.map f
    lateInput := t.lateInput.map f
    outsideInput := t.outsideInput.map f
    longest := (t.longest.map f).eraseDups }

/-- Runs both sides with every input that `walk` comes to, until one shows a difference. -/
def trials (walk : (Values → IO Bool) → IO (Option Values)) (outcome : Values → Outcome) : IO (Trials Values) := do
  let same ← IO.mkRef 0
  let late ← IO.mkRef (0, none)
  let outside ← IO.mkRef (0, none)
  let left ← IO.mkRef (0, #[])
  let right ← IO.mkRef (0, #[])
  let found ← walk fun values => do
    match outcome values with
    | .difference => return true
    | .same m n =>
      same.modify (· + 1)
      if (← left.get).1 < m then left.set (m, values)
      if (← right.get).1 < n then right.set (n, values)
    | .late => late.modify fun (count, input) => (count + 1, input <|> some values)
    | .outside => outside.modify fun (count, input) => (count + 1, input <|> some values)
    | .nothing => pure ()
    return false
  return {
    input := found
    same := ← same.get
    late := (← late.get).1
    lateInput := (← late.get).2
    outside := (← outside.get).1
    outsideInput := (← outside.get).2
    longest := ([← left.get, ← right.get].filterMap fun (steps, values) =>
      if steps = 0 then none else some values).eraseDups }

def Question.find (q : Question) (start : Values) (milliseconds : Nat) : IO (Trials Values) := do
  let began ← IO.monoMsNow
  let go (limit deadline : Nat) : IO (Trials Values) := do
    let t ← trials (q.search start deadline) (q.outcome limit)
    return { t with input := t.input.bind q.simplify }
  let deadline := began + milliseconds
  if q.straight then return ← go searchStepLimit deadline
  let first ← go 256 (began + milliseconds / 2)
  if first.input.isSome then return first
  return { first with late := 0, lateInput := none }.or (← go searchStepLimit deadline)

end Matchmark.Prove.Search
