/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory

/-!
# Inputs

Both searches need an input that counts, so one that meets the conditions of the claim. If there is none, this
finds out which conditions contradict each other.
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

/-- These bytes in the order of their addresses. If an address comes twice, its first byte counts. -/
def sortedBytes (bytes : List (Word × BitVec 8)) : List (Word × BitVec 8) :=
  ((bytes.mergeSort (·.1.toNat ≤ ·.1.toNat)).splitBy (·.1 == ·.1)).filterMap (·.head?)

/-- The bytes that the claim gives numbers for, at the addresses that these registers make. -/
def knownBytes (c : Claim) (r : Regs) : List (Word × BitVec 8) :=
  c.known.flatMap fun k => k.bytes.zipIdx.map fun (byte, i) => (read r k.reg + k.offset + .ofNat 32 i, byte)

/-- The same input with the bytes that the claim gives numbers for. They take the place of other bytes there. -/
def Input.withKnown (input : Input) (c : Claim) : Input :=
  if c.known.isEmpty then input
  else { input with bytes := (sortedBytes (knownBytes c input.regs ++ input.bytes)).filter (·.2 ≠ 0#8) }

/-- The same input with these registers. Bytes that the claim gives numbers for move with them. -/
def Input.withRegisters (input : Input) (c : Claim) (registers : List (Reg × Word)) : Input :=
  let old := (knownBytes c input.regs).map (·.1)
  ({ registers, bytes := input.bytes.filter (·.1 ∉ old) } : Input).withKnown c

/-- What the value of a register has to be below. -/
def limitOf (conditions : List Cond) (reg : Reg) : Nat :=
  conditions.foldl (init := 2 ^ 32) fun
    | limit, .below r value => if r = reg then min limit value.toNat else limit
    | limit, .eq .. | limit, .multipleOf .. | limit, .signed .. | limit, .apart .. => limit

/-- What the value of a register has to be a multiple of. -/
def multipleOf (conditions : List Cond) (reg : Reg) : Nat :=
  conditions.foldl (init := 1) fun
    | step, .multipleOf r n => if r = reg then step.lcm n else step
    | step, .eq .. | step, .below .. | step, .signed .. | step, .apart .. => step

/--
A value of this register that is in the signed ranges that the conditions ask for, and below what they ask for.
That is this one if it is. Another one keeps its lowest bits, if that gives a number below the limit.
-/
def inRange (conditions : List Cond) (reg : Reg) (value : Word) : Word :=
  conditions.foldl (init := value) fun
    | v, .signed r bits =>
      if r ≠ reg then v else
        let extended := (v.setWidth bits).signExtend 32
        let limit := limitOf conditions reg
        if extended.toNat < limit then extended else .ofNat 32 (v.toNat % min limit (2 ^ (bits - 1)))
    | v, .eq .. | v, .below .. | v, .multipleOf .. | v, .apart .. => v

/-- A number that meets the conditions about this register alone, if one does. That is this one if it meets them. -/
def fitted (conditions : List Cond) (reg : Reg) (value : Word) : Word :=
  let v := (inRange conditions reg (.ofNat 32 (value.toNat % limitOf conditions reg))).toNat
  .ofNat 32 (v - v % multipleOf conditions reg)

/-- Whether a condition is about this register. -/
private def mentions (reg : Reg) : Cond → Bool
  | .eq r _ | .below r _ | .multipleOf r _ | .signed r _ => r = reg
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
    | .eq .. | .below .. | .multipleOf .. | .signed .. => []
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
    | .below .. | .multipleOf .. | .signed .. | .apart .. => none

/--
An input that meets all the conditions. It is this one if that does, and otherwise one in which some parts
that have to be `apart` are at other places. The search for them can end without an input although there is one.
-/
def Input.moved (input : Input) (conditions : List Cond) : Option Input :=
  let waiting := (conditions.flatMap fun
    | .apart a b => [a.reg, b.reg]
    | .eq .. | .below .. | .multipleOf .. | .signed .. => []).eraseDups.filter (· ∉ fixed conditions)
  let broken := conditions.filter fun c => !decide (c.Holds input.regs)
  if broken.isEmpty then some input
  else if broken.any fun c => !waiting.any (mentions · c) then none
  else (settle conditions waiting.length waiting input).run' 20000

/--
These conditions without some that are not needed to contradict each other. They have to contradict each other, and
so do all lists with more conditions than one that does. Without any one of those that are left, the others do not.
-/
def needed {Condition : Type} (contradicts : List Condition → Bool) (conditions : List Condition) : List Condition :=
  go [] conditions
where
  /-- `kept` are needed together with all of these. -/
  go (kept : List Condition) : List Condition → List Condition
    | [] => kept
    | condition :: others =>
      if contradicts (kept ++ others) then go kept others else go (kept ++ [condition]) others

/-- Why there is no input that meets the conditions. -/
inductive NoInput
  /-- these contradict each other, and none of them can be left out -/
  | contradiction (conditions : List Cond)
  /-- the search found none, and there may be one -/
  | notFound
  deriving DecidableEq, Repr

/-- The input in which each register has the value that it has to equal, or else zero. -/
private def equalOrZero (conditions : List Cond) : Input :=
  { registers := conditions.filterMap fun
      | .eq reg value => some (reg, value)
      | .below .. | .multipleOf .. | .signed .. | .apart .. => none }

/--
Whether these conditions contradict each other for certain. Zero is a multiple of every number, in every signed
range and below everything that anything is below, so a condition on one register that `equalOrZero` does not meet is
one that no input meets together with the others. That is also so for two parts that have to be `apart`, if they are at
the same register or at registers that have to equal numbers.
-/
private def contradictory (conditions : List Cond) : Bool :=
  let settled : Cond → Bool
    | .apart a b => a.reg = b.reg || (a.reg ∈ fixed conditions && b.reg ∈ fixed conditions)
    | .eq .. | .below .. | .multipleOf .. | .signed .. => true
  conditions.any fun c => settled c && !decide (c.Holds (equalOrZero conditions).regs)

/--
An input that meets all the conditions, or what is known if there is none. A register gets the value it has
to equal, or else zero. Only two parts at different registers, which have to be `apart`, can need other values.
-/
def Input.meeting (conditions : List Cond) : Except NoInput Input :=
  if contradictory conditions then .error (.contradiction (needed contradictory conditions))
  else match (equalOrZero conditions).moved conditions with
    | some input => .ok input
    | none => .error .notFound

end Matchmark.Prove
