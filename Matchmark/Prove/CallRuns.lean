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

/-- Runs both sides of a claim on one stack, from the same registers and memory, with the same answers. -/
def runs (c : Calls.Claim) (input : Input) (answers : Nat → Answer) (limit : Nat := 10000) : Runs :=
  let values := input.values
  let parts := c.function.regions (regsOf values)
  let memory : Fast.Memory := { parts, first := input.memory }
  ⟨run (c.leftSide (regsOf values)) input.stack answers c.function.left values memory limit,
    run (c.rightSide (regsOf values)) input.stack answers c.function.right values memory limit⟩

/-! ## What counts at a call and at the end -/

private def readings (values : Fast.Values) (registers : List Reg) : List (Reg × Word) :=
  registers.eraseDups.map fun i => (i, Fast.get values i)

/-- Each byte of the parts, with its address for the registers `regs` -/
private def partBytes (parts : List Calls.Memory) (regs : Regs) : List Word :=
  parts.flatMap fun p => (List.range p.size).map fun n => (p.region regs).base + .ofNat 32 n

/-- The addresses of the bytes that the code stored since the run began or since the last call, the lowest first -/
private def stored (memory : Fast.Memory) : List Word :=
  (memory.changed.keys.flatMap fun place => (List.range 4).map fun k => place + .ofNat 32 k).mergeSort
    fun a b => a.toNat ≤ b.toNat

/-- The registers that the description of the called function names, and `gp` and `tp`, with their values -/
def Event.registers (event : Event) : List (Reg × Word) :=
  readings event.values (event.function.args ++ event.function.mayRead ++ [3#5, 4#5])

/--
The bytes that count at the call, each with its address: those of the named parts, except for `fill` parts, and
those outside of the stack `S` that the code stored since the last call.
-/
def Event.bytes (S : Stack) (event : Event) : List (Word × BitVec 8) :=
  let parts := partBytes (event.function.memory.filter (·.use != .fill)) (regsOf event.values)
  let outside := (stored event.memory).filter fun a => ¬ S.Has a
  (parts ++ outside).eraseDups.map fun a => (a, byteAt event.memory a)

/-! ## The comparison -/

/-- Where two runs differ. A byte is named by its address on each side. -/
inductive Place where
  /-- one side calls this function, and the other side calls another one, or returns (`none`) -/
  | function (left right : Option String)
  | register (i : Reg)
  | byte (left right : Word)
  /-- the address to which the function returns -/
  | target
  /-- the description of the called function covers the call on one side only -/
  | conditions
  /-- two parts of memory share a byte on one side and not on the other -/
  | overlap (left right : Word)
  /-- a side does not get to a call or to its end -/
  | unfinished
  deriving DecidableEq, Repr

/-- The first place where the two sides differ -/
structure Difference where
  /-- whether an input of this kind shows `Different`. Otherwise the difference perhaps does not count. -/
  counts : Bool
  /-- the number of the call, from 1. `none` stands for the end. -/
  call : Option Nat
  place : Place
  deriving DecidableEq, Repr

/-- The two stacks of a comparison, and the registers at the start on each side -/
private structure Context where
  claim : Calls.Claim
  S : Stack
  T : Stack
  s₀ : Fast.Values
  t₀ : Fast.Values

private def Context.outside (x : Context) (a : Word) : Bool := ¬ x.S.Has a && ¬ x.T.Has a

/-- The first register that differs. A protected register that each side left as it was does not. -/
private def Context.register (x : Context) (l r : Fast.Values) (registers : List Reg) : Option Place :=
  (registers.find? fun i => Fast.get l i != Fast.get r i &&
      !(i ∈ kept && i ∉ x.claim.function.results && Fast.get l i == Fast.get x.s₀ i &&
        Fast.get r i == Fast.get x.t₀ i)).map .register

/-- The first byte that differs, of those at these pairs of addresses -/
private def byte (l r : Fast.Memory) (pairs : List (Word × Word)) : Option Place :=
  (pairs.find? fun (a, b) => byteAt l a != byteAt r b).map fun (a, b) => .byte a b

/-- The first byte outside of both stacks that differs. Only what was stored since the last call can. -/
private def Context.outsideByte (x : Context) (l r : Fast.Memory) (skip : Word → Bool) : Option Place :=
  byte l r <| (((stored l ++ stored r).eraseDups.mergeSort fun a b => a.toNat ≤ b.toNat).filter fun a =>
    x.outside a && !skip a).map fun a => (a, a)

private def pairs (parts : List Calls.Memory) (l r : Fast.Values) : List (Word × Word) :=
  (partBytes parts (regsOf l)).zip (partBytes parts (regsOf r))

/-- The first two bytes that are one byte on one side and two on the other (`Function.Alike.shape`) -/
private def Context.shape (x : Context) (all : List (Word × Word)) : Option Place :=
  let outside := all.find? fun (a, b) => a != b && (x.outside a || x.outside b)
  let shared := all.findSome? fun (a, b) => all.find? fun (a', b') => (a == a') != (b == b')
  (outside <|> shared).map fun (a, b) => .overlap a b

/-- Compares two calls of one function. `clean` is false if an earlier call already broke a condition. -/
private def Context.call (x : Context) (number : Nat) (clean : Bool) (l r : Event) : Option Difference :=
  let f := l.function
  let certain := (x.register l.values r.values f.args).orElse fun _ =>
    byte l.memory r.memory (pairs (f.memory.filter (·.use != .fill)) l.values r.values)
  match certain with
  | some place => some ⟨clean && l.ready && r.ready, some number, place⟩
  | none =>
    let perhaps := (if l.ready != r.ready then some Place.conditions else none)
      |>.orElse (fun _ => x.register l.values r.values (f.mayRead ++ [3#5, 4#5]))
      |>.orElse (fun _ => x.outsideByte l.memory r.memory fun _ => false)
      |>.orElse (fun _ => x.shape (pairs f.memory l.values r.values))
    perhaps.map (⟨false, some number, ·⟩)

/-- Compares the two ends. Both sides made the same calls before. -/
private def Context.stop (x : Context) (clean : Bool) : Stop → Stop → Option Difference
  | .returned a l lm, .returned b r rm =>
    let f := x.claim.function
    let aligned := a &&& 3#32 == 0#32 && b &&& 3#32 == 0#32
    let inPart (address : Word) := f.memory.any fun p => decide ((p.region (regsOf x.s₀)).Has address 1)
    let parts := f.memory.filter (·.use != .scratch)
    let place := (if a != b then some Place.target else none)
      |>.orElse (fun _ => x.register l r (kept ++ f.results))
      |>.orElse (fun _ => x.outsideByte lm rm inPart)
      |>.orElse (fun _ => byte lm rm (pairs parts x.s₀ x.t₀))
    place.map (⟨clean && aligned, none, ·⟩)
  | .noReturn, .noReturn | .stuck, .stuck | .late, .late => none
  | _, _ => some ⟨false, none, .unfinished⟩

/-- Whether a side that makes no more calls returns to a multiple of four, as `Point.Covered` asks. -/
private def Stop.covered : Stop → Bool
  | .returned target .. => target &&& 3#32 == 0#32
  | _ => false

/-- Compares the calls one by one, and then the ends. -/
private def Context.calls (x : Context) (leftStop rightStop : Stop) :
    Nat → Bool → List Event → List Event → Option Difference
  | _, clean, [], [] => x.stop clean leftStop rightStop
  | number, clean, l :: ls, r :: rs =>
    if l.function = r.function then
      match x.call number clean l r with
      | some difference => some difference
      | none => x.calls leftStop rightStop (number + 1) (clean && l.ready && r.ready) ls rs
    else some ⟨clean && l.ready && r.ready, some number, .function l.function.name r.function.name⟩
  | number, clean, l :: _, [] => some <| match rightStop with
    | .returned .. => ⟨clean && l.ready && rightStop.covered, some number, .function l.function.name none⟩
    | _ => ⟨false, some number, .unfinished⟩
  | number, clean, [], r :: _ => some <| match leftStop with
    | .returned .. => ⟨clean && r.ready && leftStop.covered, some number, .function none r.function.name⟩
    | _ => ⟨false, some number, .unfinished⟩

private def Context.compare (x : Context) (l r : Run) : Option Difference :=
  x.calls l.stop r.stop 1 true l.calls r.calls

/-- How far apart the two stacks of the second trial are -/
private def apart : Nat := 0x40000000

/--
The first place where trial runs of the two sides differ, or `none` if they show no difference.

The runs begin as in `Claim.Different`: on one stack, with the same registers and memory. A difference there can
count. If there is none, the right side runs again on a stack at another place, with its stack pointer and what
its stack holds moved there, as `Claim.Equivalent` allows. What differs only then comes from an address in a
stack, and perhaps does not count.
-/
def compare (c : Calls.Claim) (input : Input) (answers : Nat → Answer) (limit : Nat := 10000) :
    Option Difference :=
  let S := input.stack
  let values := input.values
  let both := runs c input answers limit
  match Context.compare ⟨c, S, S, values, values⟩ both.left both.right with
  | some difference => some difference
  | none =>
    let up := S.high + apart ≤ 2 ^ 32
    let T : Stack := if up then ⟨S.low + apart, S.high + apart⟩ else ⟨S.low - apart, S.high - apart⟩
    let shift : Word := if up then .ofNat 32 apart else 0#32 - .ofNat 32 apart
    let moved := values.set! 2 (Fast.get values 2#5 + shift)
    let memory : Fast.Memory :=
      { parts := c.function.regions (regsOf moved)
        first := fun place => input.memory (if T.Has place then place - shift else place) }
    let right := run (c.rightSide (regsOf moved)) T answers c.function.right moved memory limit
    (Context.compare ⟨c, S, T, values, moved⟩ both.left right).map ({ · with counts := false })

end Matchmark.Prove.CallRuns
