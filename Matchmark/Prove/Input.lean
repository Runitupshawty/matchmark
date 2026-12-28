/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory

/-!
# Inputs, and claims that no search can settle

Both searches need an input that counts. Some claims can be ruled out before any search starts:
the model does not cover the code, or there is no input that meets the conditions.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/-- What some registers and bytes of memory hold when the code is entered. All others hold zero. -/
structure Input where
  registers : List (Reg × Word) := []
  /-- addresses, and the byte at each of them -/
  bytes : List (Word × BitVec 8) := []
  deriving DecidableEq, Repr

/-- The registers for an input. -/
def Input.regs (input : Input) : Regs :=
  fun i => (input.registers.lookup i).getD 0#32

/-- Memory for an input. -/
def Input.mem (input : Input) : Mem :=
  fun address => (input.bytes.lookup address).getD 0#8

/-- Registers and memory for an input. -/
def Input.state (input : Input) : State := ⟨input.regs, input.mem⟩

/-- What the value of a register has to be below. -/
def limitOf (conditions : List Cond) (reg : Reg) : Nat :=
  conditions.foldl (init := 2 ^ 32) fun
    | limit, .below r value => if r = reg then min limit value.toNat else limit
    | limit, .eq .. | limit, .multipleOf .. | limit, .apart .. => limit

/-- What the value of a register has to be a multiple of. -/
def multipleOf (conditions : List Cond) (reg : Reg) : Nat :=
  conditions.foldl (init := 1) fun
    | step, .multipleOf r n => if r = reg then step.lcm n else step
    | step, .eq .. | step, .below .. | step, .apart .. => step

/-- Whether a condition is about this register. -/
private def mentions (reg : Reg) : Cond → Bool
  | .eq r _ | .below r _ | .multipleOf r _ => r = reg
  | .apart a b => a.reg = reg || b.reg = reg

/--
Values to try for a register: the one that it has, zero, and those that put one of its parts right behind a part
at another register, unless that one is among those that wait for a value. Parts for which there are places also
have such ones, because a register can go down until it is zero or one of its parts gets to the end of another.
-/
private def places (conditions : List Cond) (regs : Regs) (waiting : List Reg) (reg : Reg) : List Word :=
  let behind := conditions.flatMap fun
    | .apart a b => [(a, b), (b, a)].filterMap fun (own, other) =>
      if own.reg = reg && other.reg ≠ reg && other.reg ∉ waiting then
        some (read regs other.reg + other.offset + .ofNat 32 other.size - own.offset)
      else none
    | .eq .. | .below .. | .multipleOf .. => []
  let step := multipleOf conditions reg
  ((read regs reg :: 0#32 :: behind).map fun v => .ofNat 32 ((v.toNat + step - 1) / step * step)).eraseDups

/--
Gives the registers that wait, `count` of them, a value one after another, so that each condition holds as
soon as all its registers have one. The state says how many values may still be tried.
-/
private def settle (conditions : List Cond) : (count : Nat) → (waiting : List Reg) → Input →
    StateM Nat (Option Input)
  | 0, _, input => return some input
  | count + 1, waiting, input => do
    for reg in waiting do
      let waiting := waiting.erase reg
      for value in places conditions input.regs waiting reg do
        if (← get) = 0 then return none
        modify (· - 1)
        let input := { input with registers := (reg, value) :: input.registers.filter (·.1 ≠ reg) }
        if conditions.all fun c => waiting.any (mentions · c) || decide (c.Holds input.regs) then
          if let some found ← settle conditions count waiting input then return some found
    return none

/-- The registers for which the conditions name a value, and `x0`. -/
private def fixed (conditions : List Cond) : List Reg :=
  0#5 :: conditions.filterMap fun
    | .eq reg _ => some reg
    | .below .. | .multipleOf .. | .apart .. => none

/--
An input that meets all the conditions. It is this one if that does, and otherwise one in which some parts
that have to be `apart` are at other places. The search for them can end without an input although there is one.
-/
def Input.moved (input : Input) (conditions : List Cond) : Option Input :=
  let waiting := (conditions.flatMap fun
    | .apart a b => [a.reg, b.reg]
    | .eq .. | .below .. | .multipleOf .. => []).eraseDups.filter (· ∉ fixed conditions)
  let broken := conditions.filter fun c => !decide (c.Holds input.regs)
  if broken.isEmpty then some input
  else if broken.any fun c => !waiting.any (mentions · c) then none
  else (settle conditions waiting.length waiting input).run' 20000

/--
An input that meets all the conditions, or what is known if there is none. A register gets the value it has
to equal, or else zero, which is a multiple of every number and below everything that anything is below. Only
two parts at different registers, which have to be `apart`, can need other values.
-/
def Input.meeting (conditions : List Cond) : Except String Input :=
  let input : Input := { registers := conditions.filterMap fun
    | .eq reg value => some (reg, value)
    | .below .. | .multipleOf .. | .apart .. => none }
  -- whether this condition says the same about every input in which each register has the value it has to equal
  let settled : Cond → Bool
    | .apart a b => a.reg = b.reg || (a.reg ∈ fixed conditions && b.reg ∈ fixed conditions)
    | .eq .. | .below .. | .multipleOf .. => true
  if conditions.any fun c => settled c && !decide (c.Holds input.regs) then .error "no input meets the conditions"
  else match input.moved conditions with
    | some input => .ok input
    | none => .error "the search found no input that meets the conditions"

/-- Why no proof covers this load or store, if that does not depend on the address. -/
def memoryObstacle (c : Claim) (i : Instr) : Option String :=
  let less (what : String) := some s!"{what}, and proofs cover only whole words"
  match i with
  | .load .. | .store .. =>
    if c.memory.isEmpty then some "uses memory, and the claim names none"
    else match i with
      | .load .byte .. | .load .byteUnsigned .. => less "loads a byte"
      | .load .half .. | .load .halfUnsigned .. => less "loads a halfword"
      | .store .byte .. => less "stores a byte"
      | .store .half .. => less "stores a halfword"
      | _ => none
  | _ => none

/-- Why no reachable path returns. Both outcomes of a branch are considered. -/
def codeObstacle (c : Claim) (side : String) (code : List Encoded) : Option String := Id.run do
  let words := code.toArray
  let mut pending : List Nat := [0]
  let mut seen : List Nat := []
  let mut unsupported : List Nat := []
  let mut hasBranch := false
  while !pending.isEmpty do
    let index := pending.head!
    pending := pending.tail!
    if index ∉ seen then
      seen := index :: seen
      match words[index]? with
      | none => pure ()
      | some word =>
        match word.decode with
        | none => unsupported := index :: unsupported
        | some .ret => return none
        | some (.branch _ _ _ offset) =>
          hasBranch := true
          pending := (index + 1) :: ((RV32.target code index offset).toList ++ pending)
        | some (.jump offset) =>
          hasBranch := true
          pending := (RV32.target code index offset).toList ++ pending
        | some i =>
          if (memoryObstacle c i).isSome then unsupported := index :: unsupported
          else pending := (index + 1) :: pending
  match unsupported.mergeSort (· ≤ ·) with
  | index :: _ =>
    let some word := words[index]? | return none
    let instruction := s!"instruction {index + 1} of the {side} code, {word.toHex}"
    match word.decode.bind (memoryObstacle c) with
    | none => return some s!"the model does not cover {instruction}"
    | some reason => return some s!"{instruction}, {reason}"
  | [] =>
    if hasBranch then return some s!"the {side} code does not get to a `ret`"
    else return some s!"the {side} code does not end with `ret`"

/-- Why neither verdict can be proved for this claim, if that is clear without a search. -/
def obstacle (c : Claim) : Option String :=
  codeObstacle c "left" c.left <|> codeObstacle c "right" c.right <|>
    match Input.meeting c.assume with
    | .ok _ => none
    | .error reason => some reason

end Matchmark.Prove
