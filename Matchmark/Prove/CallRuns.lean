/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls
import Matchmark.Prove.Fast

/-!
# Trial runs of code with calls

A function that the claim only names has no code, so a trial run makes up what it answers. `run` follows one side
of a claim from a start to its end and takes the answers for the first, second, third call and so on from a list
without an end. Both sides get the same list. A made-up answer is one of those that `Function.Answers` in
`Matchmark/Trusted/Calls.lean` allows, so a difference that counts is a hint for an input that shows `Different`.

The runs do what `Side.follow` in `Matchmark/Prove/Calls.lean` does, with arrays and tables in place of functions.
Nothing is proved about them: the search uses them as hints, and they are not trusted.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallRuns

open RV32 Calls

/-! ## Answers -/

/-- What a named function answers at one call. The call decides which of these numbers go where. -/
structure Answer where
  /-- the value of each register that the function may change -/
  register : Reg → Word
  /-- a byte of memory outside of the stack, by its address, or of the stack, by its distance from the low end -/
  byte : Word → BitVec 8
  /-- a byte of a part in the stack that the function writes to, by the number of the part and the place in it -/
  part : Nat → Nat → BitVec 8

/-- Mixes the bits of a number (the last step of SplitMix64). -/
private def mix (x : UInt64) : UInt64 :=
  let x := x + 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

private def made (numbers : List Nat) : Nat :=
  (numbers.foldl (fun x n => mix (x ^^^ .ofNat n)) 0).toNat

/-- Made-up answers, the same for the same seed. The first call has the number 0. -/
def madeUp (seed call : Nat) : Answer where
  register i := .ofNat 32 (made [seed, call, 1, i.toNat])
  byte a := .ofNat 8 (made [seed, call, 2, a.toNat])
  part j n := .ofNat 8 (made [seed, call, 3, j, n])

/--
A register after a call. The protected registers stay, unless the function returns something in them. All others
get the same number on both sides.
-/
def Answer.registerAfter (answer : Answer) (f : Function) (before : Regs) (i : Reg) : Word :=
  if i ∈ f.results ∨ i ∉ kept then answer.register i else before i

/--
A byte of memory after a call. `regs` are the registers at the call. Memory outside of the stack gets a number
for its address. The stack of the caller stays, except for parts that the function writes to: those get a number
for their place in the part, which is the same on both sides wherever the two stacks keep the part. Below the
stack pointer, and in parts that are only `scratch`, the number goes with the place in the stack, so it is the
same on both sides at the same address.
-/
def Answer.byteAfter (answer : Answer) (f : Function) (S : Stack) (regs : Regs) (address : Word)
    (before : BitVec 8) : BitVec 8 :=
  let relative := address - .ofNat 32 S.low
  if ¬ S.Has address then answer.byte address
  else if S.Free regs address then answer.byte relative
  else
    let parts := f.memory.zipIdx.filter fun (p, _) => decide ((p.region regs).Has address 1)
    if parts.all (·.1.use == .read) then before
    else match parts.find? (·.1.use != .scratch) with
      | some (p, j) => answer.part j (address - (p.region regs).base).toNat
      | none => answer.byte relative

/-! ## Runs -/

/-- The registers as the model has them -/
def regsOf (values : Fast.Values) : Regs := fun i => Fast.get values i

def byteAt (memory : Fast.Memory) (address : Word) : BitVec 8 :=
  (memory.load address 1).setWidth 8

/-- Memory after a call. It has no stored bytes: what the code stored before is a part of what was there. -/
private def afterCall (answer : Answer) (f : Function) (S : Stack) (regs : Regs) (memory : Fast.Memory) :
    Fast.Memory :=
  { parts := memory.parts
    first := fun place =>
      -- one look at the memory before the call, or the time doubles and more with each call
      let old := memory.word place
      let byte (k : Nat) : BitVec 8 :=
        answer.byteAfter f S regs (place + .ofNat 32 k) (old.extractLsb' (8 * k) 8)
      byte 3 ++ byte 2 ++ byte 1 ++ byte 0 }

/-- A call of a function that is only named: the registers and the memory when it is called. -/
structure Event where
  function : Function
  values : Fast.Values
  memory : Fast.Memory
  /-- whether the description of the function covers this call (`Function.Ready`) -/
  ready : Bool

/-- How a run ends -/
inductive Stop where
  /-- the function that is compared returned -/
  | returned (target : Word) (values : Fast.Values) (memory : Fast.Memory)
  /-- it called a function that never returns -/
  | noReturn
  /-- it does something that the model does not cover -/
  | stuck
  /-- it did not end within the limit on steps -/
  | late

/-- One side of a run: its calls, the first one first, and its end. -/
structure Run where
  calls : List Event
  stop : Stop

private inductive Position where
  | at (pc : Word) (back : List Word)
  | call (f : Function) (back : List Word)
  | exit (target : Word)
  | stuck

private def goTo (side : Side) (pc : Word) (back : List Word) : Position :=
  match side.named.find? (·.1 = pc) with
  | some (_, f) => .call f back
  | none => .at pc back

private def comeBack (side : Side) (ra : Word) (back : List Word) : Position :=
  let target := ra &&& 0xfffffffe#32
  match back with
  | [] => .exit target
  | latest :: rest => if target = latest then goTo side latest rest else .stuck

/--
Runs one side from the instruction at `entry`, for at most `limit` instructions and calls. `S` is its stack, and
`answers` has the answer for each call by its number.
-/
def run (side : Side) (S : Stack) (answers : Nat → Answer) (entry : Word) (input : Fast.Values)
    (start : Fast.Memory) (limit : Nat := 10000) : Run := Id.run do
  let mut position : Position := .at entry []
  let mut values := input
  let mut memory := start
  let mut calls : Array Event := #[]
  for _ in [:limit] do
    match position with
    | .exit target => return ⟨calls.toList, .returned target values memory⟩
    | .stuck => return ⟨calls.toList, .stuck⟩
    | .call f back =>
      let regs := regsOf values
      let answer := answers calls.size
      calls := calls.push ⟨f, values, memory, decide (f.Ready S regs)⟩
      unless f.returns do return ⟨calls.toList, .noReturn⟩
      let ra := Fast.get values 1#5
      values := .ofFn (n := 32) fun i => answer.registerAfter f regs (.ofNat 5 i.val)
      memory := afterCall answer f S regs memory
      position := comeBack side ra back
    | .at pc back =>
      match fetch side.code pc with
      | none => position := .stuck
      | some i =>
        let after := pc + .ofNat 32 i.size
        match callOffset i, i.decode with
        | some offset, _ =>
          values := values.set! 1 after
          position := goTo side (pc + offset) (after :: back)
        | none, none => position := .stuck
        | none, some (.branch c a b offset) =>
          position := goTo side (if c.eval (Fast.get values a) (Fast.get values b) then pc + offset else after) back
        | none, some (.jump offset) => position := goTo side (pc + offset) back
        | none, some .ret => position := comeBack side (Fast.get values 1#5) back
        | none, some (.load op rd base offset) =>
          let address := Fast.get values base + offset
          if allowed side.memory address op.size false then
            values := values.set! rd.toNat (op.extend (memory.load address op.size))
            position := goTo side after back
          else position := .stuck
        | none, some (.store op base value offset) =>
          let address := Fast.get values base + offset
          if allowed side.memory address op.size true then
            memory := memory.store address (Fast.get values value) op.size
            position := goTo side after back
          else position := .stuck
        | none, some instruction =>
          values := Fast.step values instruction
          position := goTo side after back
  match position with
  | .exit target => return ⟨calls.toList, .returned target values memory⟩
  | .stuck => return ⟨calls.toList, .stuck⟩
  | _ => return ⟨calls.toList, .late⟩

/-! ## Both sides of a claim -/

/-- What both sides start with -/
structure Input where
  stack : Stack := ⟨0x7000, 0x8000⟩
  /-- registers that are not here hold zero -/
  registers : List (Reg × Word)
  /-- the word at each multiple of four -/
  memory : Word → Word := fun _ => 0#32

def Input.values (input : Input) : Fast.Values :=
  Fast.valuesOf { registers := input.registers }

/-- The trial runs of the two sides of a claim -/
structure Runs where
  left : Run
  right : Run

end Matchmark.Prove.CallRuns
