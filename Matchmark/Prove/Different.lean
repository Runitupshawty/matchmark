/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Search
import Matchmark.Prove.Run
import Matchmark.Prove.Workshop

/-!
# Looking for an input on which the two pieces of code disagree

Runs both sides on as many inputs as the time allows. An input that shows a difference is then
proved to show it. If there is none, the inputs with the longest runs say how long the code can take.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Different

open RV32
open System (FilePath)

/-- All registers. The search tries millions of inputs, and arrays are faster than functions. -/
private abbrev Values := Array Word

private def get (values : Values) (i : Reg) : Word :=
  if i = 0#5 then 0#32 else values[i.toNat]!

/-- Does the same as `exec` in the model. -/
private def step (values : Values) : Instr → Values
  | .reg op rd rs1 rs2 => values.set! rd.toNat (op.eval (get values rs1) (get values rs2))
  | .imm op rd rs1 value => values.set! rd.toNat (op.eval (get values rs1) value)
  | .lui rd value => values.set! rd.toNat value
  | .branch .. | .jump .. | .load .. | .store .. | .ret => values

/-- What a word of the code does. Decoded once, with the index that a branch or a jump leads to. -/
private inductive PreparedInstr where
  | ordinary (i : Instr)
  | branch (condition : Branch) (a b : Reg) (target : Option Nat)
  | jump (target : Option Nat)
  | ret
  /-- a load or store -/
  | memory
  | unsupported

private def prepare (code : List Encoded) : Array PreparedInstr :=
  (code.zipIdx.map fun (word, index) => (show PreparedInstr from
    match word.decode with
    | none => .unsupported
    | some (.load ..) | some (.store ..) => .memory
    | some (.branch c a b offset) => .branch c a b (RV32.target code index offset)
    | some (.jump offset) => .jump (RV32.target code index offset)
    | some .ret => .ret
    | some i => .ordinary i)).toArray

/-- How a run ends. -/
private inductive End where
  /-- at a `ret`, with these registers and after so many steps -/
  | returned (values : Values) (steps : Nat)
  /-- not within the limit on steps, or at a place from which the code never returns -/
  | late
  /-- at a load or store, because these runs have no memory -/
  | memory

private def runPrepared (code : Array PreparedInstr) (limit : Nat) (input : Values) : End := Id.run do
  let mut values := input
  let mut index : Nat := 0
  for count in [:limit] do
    match code[index]? with
    | none | some .unsupported => return .late
    | some .memory => return .memory
    | some .ret => return .returned values (count + 1)
    | some (.ordinary i) =>
      values := step values i
      index := index + 1
    | some (.branch condition a b target) =>
      if condition.eval (get values a) (get values b) then
        match target with
        | some next => index := next
        | none => return .late
      else index := index + 1
    | some (.jump target) =>
      match target with
      | some next => index := next
      | none => return .late
  return .late

/-- The register an instruction writes. Writing `x0` does nothing. -/
private def written : Instr → Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd _ => rd
  | .branch .. | .jump .. | .load .. | .store .. | .ret => 0#5

private def reads : Instr → List Reg
  | .reg _ _ rs1 rs2 => [rs1, rs2]
  | .imm _ _ rs1 _ => [rs1]
  | .branch _ a b _ => [a, b]
  | .lui .. | .jump .. | .load .. | .store .. | .ret => []

/-- The registers whose values before the code can matter for the `wanted` ones after it. -/
private def neededFor (wanted : List Reg) (code : List Instr) : List Reg :=
  code.foldr (init := wanted) fun i needed =>
    if written i ∈ needed then (needed.filter (· ≠ written i) ++ reads i).eraseDups else needed

/--
The instructions that some way through the code gets to, without jumps and `ret`. A way ends at a load or store,
and the second result says whether all of them do that.
-/
private def reachableInstructions (code : Array PreparedInstr) : List Instr × Bool := Id.run do
  let mut pending := [0]
  let mut seen : List Nat := []
  let mut found : List Instr := []
  let mut ends : List PreparedInstr := []
  while !pending.isEmpty do
    let index := pending.head!
    pending := pending.tail!
    if index ∉ seen then
      seen := index :: seen
      match code[index]? with
      | some (.ordinary i) =>
        found := i :: found
        pending := (index + 1) :: pending
      | some (.branch c a b target) =>
        found := .branch c a b 0#32 :: found
        pending := (index + 1) :: (target.toList ++ pending)
      | some (.jump target) => pending := target.toList ++ pending
      | none => ends := .unsupported :: ends
      | some last => ends := last :: ends
  return (found, !ends.isEmpty && ends.all (· matches .memory))

/-- One side of a claim, prepared for many runs. -/
private structure Side where
  /-- what runs before the `ret`, if there are no branches and jumps on the way -/
  straight : Option (List Instr)
  code : Array PreparedInstr
  reachable : List Instr
  /-- whether every way through the code comes to a load or store -/
  needsMemory : Bool

private def Side.of (code : List Encoded) : Side :=
  let prepared := prepare code
  let (reachable, needsMemory) := reachableInstructions prepared
  { straight := instructions code, code := prepared, reachable, needsMemory }

/-- Like `runPrepared`. The limit is only for code with branches and jumps. -/
private def Side.run (side : Side) (limit : Nat) (input : Values) : End :=
  match side.straight with
  | some code => .returned (code.foldl step input) (code.length + 1)
  | none => runPrepared side.code limit input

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
  let changed := ((left.reachable ++ right.reachable).map written).eraseDups.filter (· ≠ 0#5)
  let watched := changed.filter (· ∉ c.mayDiffer)
  -- the return address counts even if the claim lets `ra` differ
  let wanted := if 1#5 ∈ changed then 1#5 :: watched else watched
  let sources := match left.straight, right.straight with
    | some l, some r => neededFor wanted l ++ neededFor wanted r
    -- one way through the code may write a register that another way leaves as it was
    | _, _ => (left.reachable ++ right.reachable).flatMap reads ++ wanted
  { claim := c, left, right, watched, sources := sources.eraseDups.filter (· ≠ 0#5) }

/--
The limit on steps with which the search begins if there are branches or jumps. Few runs take longer,
and those that never end would use up the time.
-/
private def quickSteps : Nat := 256

private abbrev Outcome := Search.Outcome

/-- Compares the registers after the two sides, which took so many steps. -/
private def Question.compare (q : Question) (a b : Values) (left right : Nat) : Outcome :=
  let x := get a 1#5
  let y := get b 1#5
  if (x ^^^ y) &&& 0xfffffffe#32 = 0#32 && q.watched.all fun reg => get a reg = get b reg then
    .same left right
  else if (x ||| y) &&& 2#32 = 0#32 then .difference
  else .nothing

private def Question.outcome (q : Question) (limit : Nat) (input : Values) : Outcome :=
  let counts := q.claim.assume.all fun
    | .eq reg value => get input reg = value
    | .below reg value => (get input reg).toNat < value.toNat
    | .multipleOf reg n => (get input reg).toNat % n = 0
    | .apart a b => decide ((Cond.apart a b).Holds (fun r => get input r))
  if !counts then .nothing
  else match q.left.straight, q.right.straight with
    -- all runs are equally long, so nobody needs the number of steps
    | some left, some right => q.compare (left.foldl step input) (right.foldl step input) 0 0
    | _, _ =>
      match q.left.run limit input with
      | .late => .late
      | .memory => .nothing
      | .returned a m =>
        match q.right.run limit input with
        | .late => .late
        | .memory => .nothing
        | .returned b n => q.compare a b m n

/-- The number of steps of the side that takes longer, if both return. -/
private def Question.steps (q : Question) (limit : Nat) (input : Values) : Option Nat := do
  let .returned _ a := q.left.run limit input | none
  let .returned _ b := q.right.run limit input | none
  return max a b

private def valuesOf (input : Input) : Values :=
  input.foldl (fun values (reg, value) => values.set! reg.toNat value) (.replicate 32 0#32)

private def inputOf (values : Values) : Input :=
  (List.range 32).filterMap fun i =>
    let reg := BitVec.ofNat 5 i
    if get values reg = 0#32 then none else some (reg, get values reg)

/--
Values worth trying: round numbers, and the numbers in the code, in what it computes in its first steps
and in the conditions, each with its neighbours.
-/
private def Question.candidates (q : Question) (start : Values) : List Word :=
  let powers := (List.range 32).map (1#32 <<< ·)
  let constants := (q.left.reachable ++ q.right.reachable).filterMap fun
    | .imm _ _ _ value | .lui _ value => some value
    | _ => none
  let computed (side : Side) : List Word := Id.run do
    let mut values := start
    let mut index : Nat := 0
    let mut seen := []
    for _ in [:quickSteps] do
      match side.code[index]? with
      | some (.ordinary i) =>
        values := step values i
        seen := get values (written i) :: seen
        index := index + 1
      | some (.branch c a b target) =>
        if c.eval (get values a) (get values b) then
          match target with
          | some next => index := next
          | none => break
        else index := index + 1
      | some (.jump (some next)) => index := next
      | _ => break
    return seen
  let limits := q.claim.assume.filterMap fun | .eq _ value | .below _ value => some value | _ => none
  ([0#32, 0xaaaaaaaa#32, 0x55555555#32] ++ powers ++ constants ++ limits ++
    computed q.left ++ computed q.right).flatMap (fun v => [v, v + 1, v - 1]) |>.eraseDups

private def Question.searchQuestion (q : Question) (start : Values) : Search.Question :=
  let conditions := q.claim.assume
  let fixed := conditions.filterMap fun | .eq reg _ => some reg | .below .. | .multipleOf .. | .apart .. => none
  let steps := (Array.range 32).map fun i => multipleOf conditions (.ofNat 5 i)
  { candidates := q.candidates start
    sources := q.sources.map (·.toNat)
    ranges := (q.sources.filter (· ∉ fixed)).map fun reg => (reg.toNat, limitOf conditions reg)
    multipleOf := fun i => steps[i]!
    outcome := q.outcome
    steps := q.steps
    straight := q.left.straight.isSome && q.right.straight.isSome }

/--
An input that shows a difference and is easier to read than this one, or the same one. `none` if
this one does not show a difference, not even with a return address that is a multiple of four.
-/
def simplify (c : Claim) (input : Input) : Option Input := do
  let q := Question.of c
  let given := valuesOf input
  let values ← [given, given.set! 1 (get given 1#5 &&& 0xfffffffc#32)].find? fun v =>
    q.outcome searchStepLimit v matches .difference
  return inputOf (← (q.searchQuestion values).simplify values)

/-- What came out of trying inputs. -/
structure Trials where
  /-- an input that shows a difference -/
  input : Option Input := none
  /-- the number of runs in which both sides gave the same results -/
  same : Nat := 0
  /-- the number of runs in which a side did not return within the limit on steps -/
  late : Nat := 0
  /-- the input of one of these runs -/
  lateInput : Option Input := none
  /--
  Of the inputs with the same results, one for which the left side takes the most steps, and one for the
  right side. There are none if neither side has a branch or a jump.
  -/
  longest : List Input := []
  /-- whether there was nothing to try, because every way through a side comes to a load or store -/
  needsMemory : Bool := false

/-- Two searches together. Both go through the same inputs from the start, one of them further. -/
def Trials.or (a b : Trials) : Trials where
  input := a.input <|> b.input
  same := max a.same b.same
  late := max a.late b.late
  lateInput := a.lateInput <|> b.lateInput
  longest := (a.longest ++ b.longest).eraseDups
  needsMemory := a.needsMemory || b.needsMemory

/-- What the runs without a difference came to, for people. -/
def Trials.text (t : Trials) : String :=
  if t.needsMemory then "There were no trial runs, because they cover only code without loads and stores."
  else s!"In {t.same} trial runs both sides gave the same results" ++
    if t.late = 0 then "." else
      s!", and in {t.late} a side did not return within {searchStepLimit} steps."

/-- Tries inputs for about this long, or until one shows a difference. -/
def find (c : Claim) (milliseconds : Nat) : IO Trials := do
  let .ok start := Input.meeting c.assume | return {}
  let q := Question.of c
  if q.left.needsMemory || q.right.needsMemory then return { needsMemory := true }
  let values := valuesOf start
  let t ← (q.searchQuestion values).find values milliseconds
  return {
    input := t.input.map inputOf
    same := t.same
    late := t.late
    lateInput := t.lateInput.map inputOf
    longest := (t.longest.map inputOf).eraseDups }

/-- Proves that this input shows a difference. -/
def prove (w : Workshop) (input : Input) (seconds : Nat) : IO (Except String FilePath) := do
  let some steps := (Question.of w.claim).steps searchStepLimit (valuesOf input)
    | return .error s!"a side does not return within {searchStepLimit} steps"
  unless shows w.claim input.regs steps do
    return .error "this input does not show a difference"
  w.try (seconds := seconds) {
    verdict := .different
    imports := ["Matchmark.Prove.Run"]
    proof :=
s!"  exact Matchmark.Prove.different_of_shows (r := {input.source}) (n := {steps})
    (by decide +kernel)" }

end Matchmark.Prove.Different
