/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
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
  | .ret => values

/-- The register an instruction writes. Writing `x0` does nothing. -/
private def written : Instr → Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd _ => rd
  | .ret => 0#5

private def reads : Instr → List Reg
  | .reg _ _ rs1 rs2 => [rs1, rs2]
  | .imm _ _ rs1 _ => [rs1]
  | .lui .. | .ret => []

/-- The registers whose values before the code can matter for the `wanted` ones after it. -/
private def neededFor (wanted : List Reg) (code : List Instr) : List Reg :=
  code.foldr (init := wanted) fun i needed =>
    if written i ∈ needed then (needed.filter (· ≠ written i) ++ reads i).eraseDups else needed

/-- A claim, prepared for trying many inputs. -/
private structure Question where
  claim : Claim
  left : List Instr
  right : List Instr
  /-- the compared registers that either side writes; the others cannot differ -/
  watched : List Reg
  /-- the registers whose first values can matter -/
  sources : List Reg

private def Question.of (c : Claim) : Question :=
  let left := c.left.filterMap decode
  let right := c.right.filterMap decode
  let changed := ((left ++ right).map written).eraseDups.filter (· ≠ 0#5)
  let watched := changed.filter (· ∉ c.mayDiffer)
  -- the return address counts even if the claim lets `ra` differ
  let wanted := if 1#5 ∈ changed then 1#5 :: watched else watched
  let sources := (neededFor wanted left ++ neededFor wanted right).eraseDups.filter (· ≠ 0#5)
  { claim := c, left, right, watched, sources }

/-- Where the results of two runs differ. -/
private inductive Place
  | returnAddress
  | register (reg : Reg)

/-- The first difference that this input shows. Inputs that do not count show none. -/
private def Question.difference (q : Question) (input : Values) : Option Place :=
  let counts := q.claim.assume.all fun
    | .eq reg value => get input reg = value
    | .below reg value => (get input reg).toNat < value.toNat
  if !counts then none
  else
    let a := q.left.foldl step input
    let b := q.right.foldl step input
    if (get a 1#5 ^^^ get b 1#5) &&& 0xfffffffe#32 ≠ 0#32 then some .returnAddress
    else (q.watched.find? fun reg => get a reg ≠ get b reg).map .register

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
  let constants := (q.left ++ q.right).filterMap fun
    | .imm _ _ _ value | .lui _ value => some value
    | _ => none
  let computed (code : List Instr) : List Word :=
    (code.foldl (init := (start, [])) fun (values, seen) i =>
      let values := step values i
      (values, get values (written i) :: seen)).2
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
    for i in q.sources do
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
      input := input.set! i (BitVec.ofNat 32 ((seed >>> 32).toNat % limit))
    if ← shows input then return input
  return none

/--
An input that shows a difference and is easier to read than this one, or the same one. `none` if
this one does not show a difference.
-/
def simplify (c : Claim) (input : Input) : Option Input := do
  let q := Question.of c
  let shows (values : Values) : Bool := (q.difference values).isSome
  let values := valuesOf input
  guard (shows values)
  let simpler := inputOf values |>.foldl (init := values) fun values (reg, value) =>
    -- small numbers first, then those with only a few leading bits
    let options := [0#32, 1#32, 2#32] ++ (List.range 32).reverse.map fun n => value >>> n <<< n
    match options.find? fun v => v.toNat < value.toNat && shows (values.set! reg.toNat v) with
    | some v => values.set! reg.toNat v
    | none => values
  return inputOf simpler

/-- Tries inputs for about this long. Returns one that shows a difference, and their number. -/
def find (c : Claim) (milliseconds : Nat) : IO (Option Input × Nat) := do
  let some start := Input.meeting c.assume | return (none, 0)
  let q := Question.of c
  let deadline := (← IO.monoMsNow) + milliseconds
  let tried ← IO.mkRef 0
  let found ← q.search (valuesOf start) deadline fun values => do
    tried.modify (· + 1)
    return (q.difference values).isSome
  return (found.bind fun values => simplify c (inputOf values), ← tried.get)

/-- Proves that this input shows a difference. -/
def prove (w : Workshop) (input : Input) (seconds : Nat) : IO (Except String FilePath) := do
  let some place := (Question.of w.claim).difference (valuesOf input)
    | return .error "this input does not show a difference"
  let regs := String.join (input.map fun (reg, value) =>
    s!"if i = {Challenge.reg reg} then {Challenge.word value} else ") ++ "0#32"
  let agree := match place with
    | .returnAddress => "agreement.1"
    | .register reg => s!"agreement.2 {Challenge.reg reg} (by decide +kernel)"
  w.try (seconds := seconds) {
    verdict := .different
    proof :=
s!"  let r : Regs := fun i => {regs}
  refine ⟨r, (run claim.left r).getD ⟨0, r⟩, (run claim.right r).getD ⟨0, r⟩, ?_, rfl, rfl, ?_⟩
  · simp [Claim.Allows, claim, Cond.Holds, RV32.read, r]
  · intro agreement
    have same := {agree}
    revert same
    decide +kernel" }

end Matchmark.Prove.Different
