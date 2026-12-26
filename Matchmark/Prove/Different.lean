/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Run
import Matchmark.Prove.Workshop

/-!
# Looking for an input on which the two pieces of code disagree

Runs both sides on as many inputs as the time allows. An input that shows a difference is then
proved to show it.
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
  | .branch .. | .jump .. | .ret => values

/-- Decoded instructions and branch targets, prepared once for all trial inputs. -/
private inductive PreparedInstr where
  | ordinary (i : Instr)
  | branch (condition : Branch) (a b : Reg) (target : Option Nat)
  | jump (target : Option Nat)
  | ret
  | unsupported

private def prepare (code : List Word) : Array PreparedInstr :=
  (code.zipIdx.map fun (word, index) => (show PreparedInstr from
    match decode word with
    | none => .unsupported
    | some (.branch c a b offset) => .branch c a b (RV32.target code index offset)
    | some (.jump offset) => .jump (RV32.target code index offset)
    | some .ret => .ret
    | some i => .ordinary i)).toArray

/-- Returns the registers and steps at `ret`; stuck and unfinished runs return nothing. -/
private def runPrepared (code : Array PreparedInstr) (limit : Nat) (input : Values) : Option (Values × Nat) := Id.run do
  let mut values := input
  let mut index : Nat := 0
  for count in [:limit] do
    match code[index]? with
    | none | some .unsupported => return none
    | some .ret => return some (values, count + 1)
    | some (.ordinary i) =>
      values := step values i
      index := index + 1
    | some (.branch condition a b target) =>
      if condition.eval (get values a) (get values b) then
        match target with
        | some next => index := next
        | none => return none
      else index := index + 1
    | some (.jump target) =>
      match target with
      | some next => index := next
      | none => return none
  return none

/-- The register an instruction writes. Writing `x0` does nothing. -/
private def written : Instr → Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd _ => rd
  | .branch .. | .jump .. | .ret => 0#5

private def reads : Instr → List Reg
  | .reg _ _ rs1 rs2 => [rs1, rs2]
  | .imm _ _ rs1 _ => [rs1]
  | .branch _ a b _ => [a, b]
  | .lui .. | .jump .. | .ret => []

/-- The registers whose values before the code can matter for the `wanted` ones after it. -/
private def neededFor (wanted : List Reg) (code : List Instr) : List Reg :=
  code.foldr (init := wanted) fun i needed =>
    if written i ∈ needed then (needed.filter (· ≠ written i) ++ reads i).eraseDups else needed

/-- Instructions reachable through either side of a branch. -/
private def reachableInstructions (code : Array PreparedInstr) : List Instr := Id.run do
  let mut pending := [0]
  let mut seen : List Nat := []
  let mut found : List Instr := []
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
      | _ => pure ()
  return found

private structure Side where
  straight : Option (List Instr)
  length : Nat
  code : Array PreparedInstr
  reachable : List Instr

private def Side.of (code : List Word) : Side :=
  let prepared := prepare code
  let straight := instructions code
  { straight, length := straight.elim 0 (fun xs => xs.length + 1),
    code := prepared, reachable := reachableInstructions prepared }

private def Side.run (side : Side) (limit : Nat) (input : Values) : Option (Values × Nat) :=
  match side.straight with
  | some code => if side.length ≤ limit then some (code.foldl step input, side.length) else none
  | none => runPrepared side.code limit input

/-- A claim, prepared for trying many inputs. -/
private structure Question where
  claim : Claim
  left : Side
  right : Side
  watched : List Reg
  sources : List Reg

private def Question.of (c : Claim) : Option Question := do
  let left := Side.of c.left
  let right := Side.of c.right
  let changed := ((left.reachable ++ right.reachable).map written).eraseDups.filter (· ≠ 0#5)
  let watched := changed.filter (· ∉ c.mayDiffer)
  let wanted := if 1#5 ∈ changed then 1#5 :: watched else watched
  let sources := match left.straight, right.straight with
    | some l, some r => neededFor wanted l ++ neededFor wanted r
    | _, _ => (left.reachable ++ right.reachable).flatMap reads ++ wanted
  return { claim := c, left, right, watched, sources := sources.eraseDups.filter (· ≠ 0#5) }

private def Question.differs (q : Question) (input : Values) (limit : Nat := searchStepLimit) : Bool := Id.run do
  let counts := q.claim.assume.all fun
    | .eq reg value => get input reg = value
    | .below reg value => (get input reg).toNat < value.toNat
  if !counts then return false
  let (a, b) ← match q.left.straight, q.right.straight with
    | some left, some right => pure (left.foldl step input, right.foldl step input)
    | _, _ => do
      let some (a, _) := q.left.run limit input | return false
      let some (b, _) := q.right.run limit input | return false
      pure (a, b)
  return (get a 1#5 ||| get b 1#5) &&& 2#32 = 0#32 &&
    ((get a 1#5 ^^^ get b 1#5) &&& 0xfffffffe#32 ≠ 0#32 ||
      q.watched.any fun reg => get a reg ≠ get b reg)

private def valuesOf (input : Input) : Values :=
  input.foldl (fun values (reg, value) => values.set! reg.toNat value) (.replicate 32 0#32)

private def inputOf (values : Values) : Input :=
  (List.range 32).filterMap fun i =>
    let reg := BitVec.ofNat 5 i
    if get values reg = 0#32 then none else some (reg, get values reg)

/--
Values worth trying: round numbers, and the numbers in the code, in what it computes and in the
conditions, each with its neighbours.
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
    for _ in [:searchStepLimit] do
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
  let limits := q.claim.assume.map fun | .eq _ value | .below _ value => value
  ([0#32, 0xaaaaaaaa#32, 0x55555555#32] ++ powers ++ constants ++ limits ++
    computed q.left ++ computed q.right).flatMap (fun v => [v, v + 1, v - 1]) |>.eraseDups

/-- Goes through inputs until `shows` holds for one or the time is up. -/
private def Question.search (q : Question) (start : Values) (deadline : Nat)
    (shows : Values → IO Bool) : IO (Option Values) := do
  if ← shows start then return start
  let candidates := q.candidates start
  -- one register at a time
  for v in candidates do
    if deadline < (← IO.monoMsNow) then return none
    for i in q.sources do
      if deadline < (← IO.monoMsNow) then return none
      let input := start.set! i.toNat v
      if ← shows input then return input
  -- two registers with related values
  for v in candidates do
    if deadline < (← IO.monoMsNow) then return none
    for i in q.sources do
      for j in q.sources do
        if i ≠ j then
          for w in [v, v + 1, v - 1, ~~~v, -v] do
            let input := (start.set! i.toNat v).set! j.toNat w
            if ← shows input then return input
  -- random values in all registers, below the limits that the conditions set
  let limit (reg : Reg) : Nat := q.claim.assume.foldl (init := 2 ^ 32) fun
    | n, .below r value => if r = reg then min n value.toNat else n
    | n, .eq .. => n
  let fixed := q.claim.assume.filterMap fun | .eq reg _ => some reg | .below .. => none
  let ranges := (q.sources.filter (· ∉ fixed)).map fun reg => (reg.toNat, limit reg)
  let mut seed : UInt64 := 0x123456789abcdef
  while (← IO.monoMsNow) < deadline do
    let mut input := start
    for (i, limit) in ranges do
      seed := seed ^^^ (seed <<< 13)
      seed := seed ^^^ (seed >>> 7)
      seed := seed ^^^ (seed <<< 17)
      let bits := if seed &&& 1 == 0 then ((seed >>> 1).toNat % 33) else 32
      let bound := min limit (2 ^ bits)
      input := input.set! i (BitVec.ofNat 32 ((seed >>> 32).toNat % bound))
    if ← shows input then return input
  return none

/--
An input that shows a difference and is easier to read than this one, or the same one. `none` if
this one does not show a difference, not even with a return address that is a multiple of four.
-/
def simplify (c : Claim) (input : Input) : Option Input := do
  let q ← Question.of c
  let given := valuesOf input
  let values ← [given, given.set! 1 (get given 1#5 &&& 0xfffffffc#32)].find? (fun v => q.differs v)
  let simpler := inputOf values |>.foldl (init := values) fun values (reg, value) =>
    -- small numbers first, then those with only a few leading bits
    let options := [0#32, 1#32, 2#32] ++ (List.range 32).reverse.map fun n => value >>> n <<< n
    match options.find? fun v => v.toNat < value.toNat && q.differs (values.set! reg.toNat v) with
    | some v => values.set! reg.toNat v
    | none => values
  return inputOf simpler

/-- Tries inputs for about this long. Returns one that shows a difference, and their number. -/
def find (c : Claim) (milliseconds : Nat) : IO (Option Input × Nat) := do
  let some q := Question.of c | return (none, 0)
  let some start := Input.meeting c.assume | return (none, 0)
  let began ← IO.monoMsNow
  let deadline := began + milliseconds
  let tried ← IO.mkRef 0
  let tryWith (limit deadline : Nat) : IO (Option Values) :=
    q.search (valuesOf start) deadline fun values => do
      tried.modify (· + 1)
      return q.differs values limit
  let straight := q.left.straight.isSome && q.right.straight.isSome
  let found ← if straight then tryWith searchStepLimit deadline else do
    let first ← tryWith 256 (began + milliseconds / 2)
    if first.isSome then pure first else tryWith searchStepLimit deadline
  return (found.bind fun values => simplify c (inputOf values), ← tried.get)

/-- Proves that this input shows a difference. -/
def prove (w : Workshop) (input : Input) (seconds : Nat) : IO (Except String FilePath) := do
  let some q := Question.of w.claim | return .error "cannot prepare this claim"
  let some (_, leftSteps) := q.left.run searchStepLimit (valuesOf input) |
    return .error "the left code did not return within the step limit"
  let some (_, rightSteps) := q.right.run searchStepLimit (valuesOf input) |
    return .error "the right code did not return within the step limit"
  let steps := max leftSteps rightSteps
  unless shows w.claim input.regs steps do
    return .error "this input does not show a difference"
  w.try (seconds := seconds) {
    verdict := .different
    imports := ["Matchmark.Prove.Run"]
    proof :=
s!"  exact Matchmark.Prove.different_of_shows (r := {input.source}) (n := {steps})
    (by decide +kernel)" }

end Matchmark.Prove.Different
