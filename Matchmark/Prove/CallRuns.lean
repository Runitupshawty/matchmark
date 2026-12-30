/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Fast
import Matchmark.Prove.VariableCheck

/-!
# Trial runs of code with calls

A function that the claim only names has no code, so a trial run makes up what it answers. `run` follows one side
of a claim from a start to its end and takes the answers for the first, second, third call and so on from a list
without an end. Both sides get the same list. A made-up answer is one of those that `Function.Answers` in
`Matchmark/Trusted/Calls.lean` allows, so a difference that counts is a hint for an input that shows `Different`.

A claim can name variables that moved (`Matchmark/Trusted/Variables.lean`). An input and the answers then have the
numbers of the left side, and the right side gets the same with what moved: the bytes of a variable at its address on
the right, and the address on the right of the same byte in each register and word that holds an address.

The runs do what `Side.follow` in `Matchmark/Prove/Calls.lean` does, with arrays and tables in place of functions.
Nothing is proved about them: the search uses them as hints, and they are not trusted.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallRuns

open RV32 Calls VariableCheck

/-- A claim with calls, as a claim that says nothing about variables -/
def plain (c : Calls.Claim) : Variables.Claim :=
  { function := { toFunction := c.function }, left := c.left, right := c.right
    calls := c.calls.map fun f => { toFunction := f }, variables := [] }

instance : Coe Calls.Claim Variables.Claim := ⟨plain⟩

/-! ## Answers

`Answer`, and what an answer does to the registers and memory, are in `Matchmark/Prove/CallCheck.lean`.
-/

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
  /-- for each conditional branch that it came to, the first one first, whether it was taken -/
  branches : List Bool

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
`answers` has the answer of each called function by the number of the call.
-/
def run (side : Side) (S : Stack) (answers : Nat → Function → Answer) (entry : Word) (input : Fast.Values)
    (start : Fast.Memory) (limit : Nat := 10000) : Run := Id.run do
  let mut position : Position := .at entry []
  let mut values := input
  let mut memory := start
  let mut calls : Array Event := #[]
  let mut branches : Array Bool := #[]
  for _ in [:limit] do
    match position with
    | .exit target => return ⟨calls.toList, .returned target values memory, branches.toList⟩
    | .stuck => return ⟨calls.toList, .stuck, branches.toList⟩
    | .call f back =>
      let regs := regsOf values
      let answer := answers calls.size f
      calls := calls.push ⟨f, values, memory, decide (f.Ready S regs)⟩
      unless f.returns do return ⟨calls.toList, .noReturn, branches.toList⟩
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
          let taken := c.eval (Fast.get values a) (Fast.get values b)
          branches := branches.push taken
          position := goTo side (if taken then pc + offset else after) back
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
  | .exit target => return ⟨calls.toList, .returned target values memory, branches.toList⟩
  | .stuck => return ⟨calls.toList, .stuck, branches.toList⟩
  | _ => return ⟨calls.toList, .late, branches.toList⟩

/-! ## Both sides of a claim -/

/-- What both sides start with, with the numbers of the left side for what moved -/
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

/-- The byte at each address, for the word at each multiple of four -/
private def bytesOf (memory : Word → Word) : Mem := fun a =>
  (memory (a &&& 0xfffffffc#32) >>> (8 * (a.toNat % 4))).setWidth 8

/-- The registers on the right at the start, for these on the left -/
def acrossValues (c : Variables.Claim) (values : Fast.Values) : Fast.Values :=
  let there := acrossState c ⟨regsOf values, fun _ => 0#8⟩
  .ofFn (n := 32) fun i => there.regs (.ofNat 5 i.val)

/-- The word at each multiple of four on the right at the start -/
private def Input.memoryAcross (input : Input) (c : Variables.Claim) : Word → Word :=
  if c.variables.isEmpty then input.memory
  else fun place =>
    let byte (k : Nat) := acrossMem c.variables (bytesOf input.memory) (place + .ofNat 32 k)
    byte 3 ++ byte 2 ++ byte 1 ++ byte 0

/-- The answers on the left. A constant keeps its bytes. -/
private def answersLeft (c : Variables.Claim) (input : Input) (answers : Nat → Answer) (call : Nat) (_ : Function) :
    Answer :=
  if c.variables.isEmpty then answers call else keepConstants c.variables (bytesOf input.memory) (answers call)

/-- The answers on the right: the same, with what moved -/
private def answersRight (c : Variables.Claim) (input : Input) (answers : Nat → Answer) (call : Nat) (f : Function) :
    Answer :=
  if c.variables.isEmpty then answers call
  else acrossAnswer c.variables (c.describe f) (answersLeft c input answers call f)

/--
Runs both sides of a claim on one stack, from the same registers and memory, with the same answers. What moved is at
its own address on each side.
-/
def runs (c : Variables.Claim) (input : Input) (answers : Nat → Answer) (limit : Nat := 10000) : Runs :=
  let values := input.values
  let across := acrossValues c values
  let left := c.leftSide (regsOf values)
  let right := c.rightSide (regsOf across)
  ⟨run left input.stack (answersLeft c input answers) c.function.left values
      { parts := left.memory, first := input.memory } limit,
    run right input.stack (answersRight c input answers) c.function.right across
      { parts := right.memory, first := input.memoryAcross c } limit⟩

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
  /-- a word in a variable that holds an address, by the address of its first byte on each side -/
  | word (left right : Word)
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
  claim : Variables.Claim
  S : Stack
  T : Stack
  s₀ : Fast.Values
  t₀ : Fast.Values

private def Context.outside (x : Context) (a : Word) : Bool :=
  ¬ x.S.Has a && ¬ x.T.Has a && decide (Variables.Elsewhere x.claim.variables a)

/--
Whether two values differ. With `sure` this asks for a difference that counts: two addresses that are near may be the
same. Without it all differ that are not the same.
-/
private def Context.differ (x : Context) (sure address : Bool) (v w : Word) : Bool :=
  if sure then decide (Variables.OtherValue x.claim.variables address v w)
  else !decide (Variables.SameValue x.claim.variables address v w)

/--
The first register that differs. A protected register that each side left as it was does not. `address` says which
registers hold an address.
-/
private def Context.register (x : Context) (sure : Bool) (address : Reg → Bool) (l r : Fast.Values)
    (registers : List Reg) : Option Place :=
  (registers.find? fun i => x.differ sure (address i) (Fast.get l i) (Fast.get r i) &&
      !(i ∈ kept && i ∉ x.claim.function.results && Fast.get l i == Fast.get x.s₀ i &&
        Fast.get r i == Fast.get x.t₀ i)).map .register

/-- `gp`, if it has not the value of the claim for each side, or not the same one if the claim gives none -/
private def Context.gp (x : Context) (l r : Fast.Values) : Option Place :=
  let same := match x.claim.gp with
    | some (left, right) => Fast.get l 3#5 == left && Fast.get r 3#5 == right
    | none => Fast.get l 3#5 == Fast.get r 3#5
  if same then none else some (.register 3#5)

/--
The first byte that differs, of those at these pairs of addresses. A byte of a word that holds an address does not
count by itself. With `sure` a byte outside of the variables does not count if it may be in the address of one.
-/
private def Context.byte (x : Context) (sure : Bool) (l r : Fast.Memory) (pairs : List (Word × Word)) : Option Place :=
  let V := x.claim.variables
  (pairs.find? fun (a, b) => byteAt l a != byteAt r b && (V.isEmpty || !decide (Variables.InWord V a) &&
    (!sure || decide (Variables.InVariable V a) ||
      !decide (Variables.UnmarkedAddress V (byteAt l) (byteAt r) a b)))).map fun (a, b) => .byte a b

/-- The first byte outside of both stacks that differs. Only what was stored since the last call can. -/
private def Context.outsideByte (x : Context) (sure : Bool) (l r : Fast.Memory) (skip : Word → Bool) : Option Place :=
  x.byte sure l r <| (((stored l ++ stored r).eraseDups.mergeSort fun a b => a.toNat ≤ b.toNat).filter fun a =>
    x.outside a && !skip a).map fun a => (a, a)

private def pairs (parts : List Calls.Memory) (l r : Fast.Values) : List (Word × Word) :=
  (partBytes parts (regsOf l)).zip (partBytes parts (regsOf r))

/-- Whether the code stored to the word around this address since the run began or since the last call -/
private def touched (memory : Fast.Memory) (a : Word) : Bool := memory.changed.contains (a &&& 0xfffffffc#32)

/--
The first byte or word of a variable that differs, of those for which `counts` holds. Only what was stored since the
last call can.
-/
private def Context.variable (x : Context) (sure : Bool) (l r : Fast.Memory) (counts : Word → Bool := fun _ => true) :
    Option Place :=
  let V := x.claim.variables
  let word := V.findSome? fun y => y.words.findSome? fun o =>
    let a := y.left + .ofNat 32 o
    let b := y.right + .ofNat 32 o
    let bytes := (List.range 4).map (BitVec.ofNat 32)
    if (bytes.any fun k => touched l (a + k) || touched r (b + k)) && (bytes.all fun k => counts (a + k)) &&
        x.differ sure true (readMem (byteAt l) a 4) (readMem (byteAt r) b 4) then some (.word a b) else none
  (x.byte sure l r <| (variablePairs V).filter fun (a, b) => (touched l a || touched r b) && counts a).orElse
    fun _ => word

/-- The first two bytes that are one byte on one side and two on the other (`Claim.Alike.shape`) -/
private def Context.shape (x : Context) (all : List (Word × Word)) : Option Place :=
  let outside := all.find? fun (a, b) => a != b && (x.outside a || x.outside b)
  let shared := all.findSome? fun (a, b) => all.find? fun (a', b') => (a == a') != (b == b')
  -- the place in a variable, by the number of the variable
  let inside (base : Variables.Variable → Word) (a : Word) : Option (Nat × Word) :=
    (x.claim.variables.zipIdx.find? fun (y, _) => y.kind != .code && (a - base y).toNat < y.size).map fun (y, k) =>
      (k, a - base y)
  let moved := all.find? fun (a, b) => inside (·.left) a != inside (·.right) b
  (outside <|> shared <|> moved).map fun (a, b) => .overlap a b

/-- Compares two calls of one function. `clean` is false if an earlier call already broke a condition. -/
private def Context.call (x : Context) (number : Nat) (clean : Bool) (l r : Event) : Option Difference :=
  let f := x.claim.describe l.function
  let read := pairs (f.memory.filter (·.use != .fill)) l.values r.values
  let certain := (x.register true f.addressAtCall l.values r.values f.args).orElse fun _ =>
    x.byte true l.memory r.memory read
  match certain with
  | some place => some ⟨clean && l.ready && r.ready, some number, place⟩
  | none =>
    let perhaps := (if l.ready != r.ready then some Place.conditions else none)
      |>.orElse (fun _ => x.register false f.addressAtCall l.values r.values f.args)
      |>.orElse (fun _ => x.byte false l.memory r.memory read)
      |>.orElse (fun _ => x.register false f.addressAtCall l.values r.values f.mayRead)
      |>.orElse (fun _ => x.gp l.values r.values)
      |>.orElse (fun _ => x.register false (fun _ => false) l.values r.values [4#5])
      |>.orElse (fun _ => x.outsideByte false l.memory r.memory fun _ => false)
      |>.orElse (fun _ => x.variable false l.memory r.memory)
      |>.orElse (fun _ => x.shape (pairs f.memory l.values r.values))
    perhaps.map (⟨false, some number, ·⟩)

/-- Compares the two ends. Both sides made the same calls before. -/
private def Context.stop (x : Context) (clean : Bool) : Stop → Stop → Option Difference
  | .returned a l lm, .returned b r rm =>
    let f := x.claim.function
    let aligned := a &&& 3#32 == 0#32 && b &&& 3#32 == 0#32
    let inPart (address : Word) := f.memory.any fun p => decide ((p.region (regsOf x.s₀)).Has address 1)
    let parts := pairs (f.memory.filter (·.use != .scratch)) x.s₀ x.t₀
    let counts (address : Word) := decide (Variables.Counts f.memory (regsOf x.s₀) address)
    let registers := (kept ++ f.results).filter fun i => i != 3#5 || x.claim.gp.isNone
    let first (sure : Bool) := (x.register sure f.addressAtReturn l r registers)
      |>.orElse (fun _ => x.outsideByte sure lm rm inPart)
      |>.orElse (fun _ => x.byte sure lm rm parts)
      |>.orElse (fun _ => x.variable sure lm rm counts)
    match (if a != b then some Place.target else none).orElse fun _ => first true with
    | some place => some ⟨clean && aligned, none, place⟩
    | none => ((first false).orElse fun _ =>
        x.register false f.addressAtReturn l r [3#5]).map (⟨false, none, ·⟩)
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

/-- How far apart the two stacks of the second trial are, the first choice first -/
private def apart : List Nat := [0x40000000, 0x20000000, 0x10000000]

/-- Another place for the stack that has no byte of a variable, and how far it is from `S` -/
private def elsewhere (c : Variables.Claim) (S : Stack) : Option (Stack × Word) :=
  apart.findSome? fun d =>
    let up := if S.high + d ≤ 2 ^ 32 then [((⟨S.low + d, S.high + d⟩ : Stack), BitVec.ofNat 32 d)] else []
    let down := if d ≤ S.low then [((⟨S.low - d, S.high - d⟩ : Stack), 0#32 - BitVec.ofNat 32 d)] else []
    (up ++ down).find? fun (T, _) => decide (ApartCheck c.variables T)

/-- A difference, and the two runs that show it -/
structure Shown where
  difference : Difference
  left : Run
  right : Run
  /-- the stack of the right side, if it is at another place than the stack of the left side -/
  moved : Option Stack := none

/--
The first place where trial runs of the two sides differ, with the runs, or `none` if they show no difference.

The runs begin as in `Claim.Different`: on one stack, with the same registers and memory, except for what moved. A
difference there can count. If there is none, the right side runs again on a stack at another place, with its stack
pointer and what its stack holds moved there, as `Claim.Equivalent` allows. What differs only then comes from an
address in a stack, and perhaps does not count.
-/
def trial (c : Variables.Claim) (input : Input) (answers : Nat → Answer) (limit : Nat := 10000) : Option Shown :=
  let S := input.stack
  let values := input.values
  let across := acrossValues c values
  let both := runs c input answers limit
  match Context.compare ⟨c, S, S, values, across⟩ both.left both.right with
  | some difference => some ⟨difference, both.left, both.right, none⟩
  | none => do
    let (T, shift) ← elsewhere c S
    let moved := across.set! 2 (Fast.get across 2#5 + shift)
    let side := c.rightSide (regsOf moved)
    let first := input.memoryAcross c
    let memory : Fast.Memory :=
      { parts := side.memory, first := fun place => first (if T.Has place then place - shift else place) }
    let right := run side T (answersRight c input answers) c.function.right moved memory limit
    (Context.compare ⟨c, S, T, values, moved⟩ both.left right).map fun d =>
      ⟨{ d with counts := false }, both.left, right, some T⟩

/-- The first place where trial runs of the two sides differ, or `none` if they show no difference (`trial`) -/
def compare (c : Variables.Claim) (input : Input) (answers : Nat → Answer) (limit : Nat := 10000) :
    Option Difference :=
  (trial c input answers limit).map (·.difference)

end Matchmark.Prove.CallRuns
