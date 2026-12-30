/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallRuns
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop
import Matchmark.Trusted.ClaimFile
import Matchmark.Show

/-!
# Looking for a difference in code with calls

The search tries inputs and answers of the named functions in trial runs (`Matchmark/Prove/CallRuns.lean`). An
example is the registers and memory at the start, the stack, and one answer for each call, the same on both sides.
The numbers come from a small set: zero, one, numbers at the ends of the ranges of signed and unsigned words, the
constants in the code, and the ends of the ranges in the conditions. Registers get numbers at the start that meet the
conditions on the compared function, and an example that still does not meet them is not tried. When the
runs show a difference that counts, the search evaluates `CallCheck.check` for the example. If that holds, it makes the
example simpler while the check still holds, and writes a proof that applies `CallCheck.different_of_check` to it. The
judge decides whether the proof holds.

A claim that says something about variables that moved goes the same way with `Matchmark/Prove/VariableCheck.lean`. Its
examples have the numbers of the left side, and what moved is at its own address on the right.

Nothing here is trusted.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallDifferent

open RV32 Calls CallRuns CallCheck

/-- An input of a claim with calls, and what the named functions answer, with the numbers of the left side -/
structure Example where
  stack : Stack
  /-- registers that are not here hold zero -/
  registers : List (Reg × Word)
  /-- bytes that are not here hold zero -/
  bytes : List (Word × BitVec 8)
  /-- the answer of the first call, of the second, and so on. Calls after these answer zeros. -/
  replies : List Reply

/-- The most instructions between two calls, as in the trial runs -/
def steps : Nat := 10000

def Example.state (e : Example) : State :=
  ⟨fun i => (e.registers.lookup i).getD 0#32, fun a => (e.bytes.lookup a).getD 0#8⟩

def Example.answers (e : Example) : List Answer := e.replies.map Reply.answer

def Example.answer (e : Example) (call : Nat) : Answer := (e.replies.getD call {}).answer

/-- The word at each multiple of four, for the trial runs -/
def Example.input (e : Example) : CallRuns.Input where
  stack := e.stack
  registers := e.registers.filter (·.1 != 0#5)
  memory place :=
    let byte (k : Nat) := (e.bytes.lookup (place + .ofNat 32 k)).getD 0#8
    byte 3 ++ byte 2 ++ byte 1 ++ byte 0

/--
Whether the claim says something about this input: the description of the compared function covers it, and what moved
fits on both sides.
-/
def Example.ready (c : Variables.Claim) (e : Example) : Bool :=
  let s := settled e.state
  if ClaimFile.moved c then decide (VariableCheck.StartCheck c e.stack s (settled (VariableCheck.acrossState c s)))
  else decide (c.function.Ready e.stack s.regs)

/-- Whether the check that the proof makes holds, evaluated here -/
def Example.holds (c : Variables.Claim) (e : Example) : Bool :=
  let s := settled e.state
  e.ready c && if ClaimFile.moved c then
      let t := settled (VariableCheck.acrossState c s)
      VariableCheck.check c e.stack s t steps e.answers (.at c.function.left [] s) (.at c.function.right [] t)
    else
      let c := ClaimFile.unmoved c
      check c e.stack s steps e.answers (.at c.function.left [] s) (.at c.function.right [] s)

/-! ## Numbers to try -/

/-- Mixes the bits of a number (the last step of SplitMix64). -/
private def mix (x : UInt64) : UInt64 :=
  let x := x + 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

/-- A number for these numbers, the same each time -/
private def made (numbers : List Nat) : Nat :=
  (numbers.foldl (fun x n => mix (x ^^^ .ofNat n)) 0).toNat

/--
The constants in a piece of code, and their neighbours. A `lui` that an `addi` on the same register follows makes
one constant of the two.
-/
private def constants (pieces : List Piece) : List Word :=
  pieces.flatMap fun p =>
    let decoded := p.code.map (·.decode)
    let single := decoded.flatMap fun
      | some (.imm _ _ _ v) | some (.lui _ v) => [v]
      | _ => []
    let sums := (decoded.zip decoded.tail).filterMap fun
      | (some (.lui rd v), some (.imm .add rd' rs w)) => if rd' == rd && rs == rd then some (v + w) else none
      | _ => none
    (single ++ sums).flatMap fun v => [v, v + 1#32, v - 1#32]

/-- The numbers at the ends of what a condition allows -/
private def limits : Cond → List Word
  | .eq _ v => [v]
  | .below _ v => [v - 1#32]
  | .multipleOf _ n => [.ofNat 32 n]
  | .signed _ bits => let top : Word := 1#32 <<< (bits - 1); [top - 1#32, -top]
  | .apart .. => []

/-- Numbers at the ends of the ranges, the constants of the code, and the limits in the conditions -/
def numbers (c : Variables.Claim) : Array Word :=
  (#[0#32, 1#32, 2#32, 0xffffffff#32, 0x7fffffff#32, 0x80000000#32, 0xff#32, 0x80#32, 0xffff#32, 0x8000#32] ++
    (constants c.left ++ constants c.right ++
      (c.function :: c.calls).flatMap (·.assume.flatMap limits)).toArray).toList.eraseDups.toArray

/-- One of the numbers, or zero for most choices of a sparse kind -/
private def pick (pool : Array Word) (dense : Bool) (key : List Nat) : Word :=
  let n := made key
  if !dense && n % 4 != 0 then 0#32 else pool[n / 4 % pool.size]!

/--
Addresses on the left for the registers and words that hold one: zero, and in each variable its first word, its second
one and its last byte
-/
def places (V : List Variables.Variable) : Array Word :=
  (0#32 :: V.flatMap fun x =>
    ([0, 4, x.size - 1].filter (· < x.size)).eraseDups.map fun n => x.left + .ofNat 32 n).toArray

/-- Where the code of the compared function starts, and from where it returns -/
private def returnAddress : Word := 0x100#32

/-- Stack pointers for the start, the first choice first. They leave room above them for arguments on the stack. -/
private def stackPointers : List Word := [0x7f00#32, 0x17f00#32, 0x107f00#32, 0x40007f00#32, 0xa0007f00#32]

/--
A stack that is only as large as the calls need: proofs go through each of its bytes. It ends above the arguments on
the stack, and leaves the compared function and the largest named function room below the stack pointer.
-/
def stackFor (c : Variables.Claim) (r : Regs) : Stack :=
  let sp := (read r 2#5).toNat
  let deepest := (c.calls.map (·.stack)).foldl max 0
  let arguments := (c.function.memory.filter (·.reg == 2#5)).map fun p =>
    (p.region r).base.toNat + p.size
  let high := (arguments.foldl max sp + 15) / 16 * 16
  ⟨sp - c.function.stack - deepest - 16, high⟩

/-- A stack pointer whose stack has no byte of a variable -/
private def stackPointer (c : Variables.Claim) : Word :=
  let fits (sp : Word) : Bool :=
    decide (VariableCheck.ApartCheck c.variables (stackFor c fun i => if i = 2#5 then sp else 0#32))
  (stackPointers.find? fits).getD 0x7f00#32

/-- Registers that the code may read: all but `zero`, `ra` and `sp` -/
private def free : List Reg := (List.range 32).filterMap fun n =>
  if n ≤ 2 then none else some (BitVec.ofNat 5 n)

/-- The bytes of the parts that the compared function gets, for the registers `r` -/
private def partBytes (f : Function) (r : Regs) : List Word :=
  f.memory.flatMap fun p => bytes (p.region r)

/--
The bytes on the left of the variables that hold data, for an example. Those in the middle of a large variable hold
zero, because each of them takes time in each run.
-/
private def variableBytes (V : List Variables.Variable) : List Word :=
  (V.filter (·.kind != .code)).flatMap fun x =>
    ((List.range x.size).filter fun n => n < 256 || x.size ≤ n + 16).map fun n => x.left + .ofNat 32 n

/-- An example made from a seed. The seed 0 gives zeros everywhere. -/
def Example.ofSeed (c : Variables.Claim) (pool : Array Word) (seed : Nat) : Example := Id.run do
  let zero := seed == 0
  let dense := seed % 2 == 1
  let value (key : List Nat) : Word := if zero then 0#32 else pick pool dense (seed :: key)
  let V := c.variables
  let addressPool := places V
  let address (key : List Nat) : Word := if zero then 0#32 else pick addressPool true (seed :: key)
  let mut registers : List (Reg × Word) := free.map fun i =>
    (i, if i ∈ c.function.addressArgs then address [1, i.toNat] else value [1, i.toNat])
  if let some (left, _) := c.gp then
    registers := registers.map fun (i, v) => (i, if i = 3#5 then left else v)
  registers := (1#5, returnAddress) :: (2#5, stackPointer c) :: registers
  -- numbers that meet the conditions, if the search finds some
  registers := registers.map fun (i, v) => (i, fitted c.function.assume i v)
  for cond in c.function.assume do
    if let .eq i v := cond then registers := registers.map fun (j, w) => if i == j then (j, v) else (j, w)
  if let some moved := ({ registers } : Prove.Input).moved c.function.assume then registers := moved.registers
  let r : Regs := fun i => if i = 0#5 then 0#32 else (registers.lookup i).getD 0#32
  let S := stackFor c r
  let byteOf (key : List Nat) : BitVec 8 := (value key).setWidth 8
  let movedBytes := variableBytes V
  let isMoved (a : Word) : Bool := V.any fun x => (a - x.left).toNat < x.size
  -- a byte of a variable, for a call or for the start. A word that holds an address gets one.
  let variableByte (key : List Nat) (a : Word) : BitVec 8 :=
    let word := V.findSome? fun x => (x.words.find? fun o => (a - (x.left + .ofNat 32 o)).toNat < 4).map fun o =>
      x.left + .ofNat 32 o
    match word with
    | some first => (address (key ++ [first.toNat])).extractLsb' (8 * (a - first).toNat) 8
    | none => byteOf (key ++ [a.toNat])
  let memory := ((partBytes c.function.toFunction r ++ addresses S).filter (!isMoved ·)).eraseDups.map
    (fun a => (a, byteOf [2, a.toNat])) ++ movedBytes.map fun a => (a, variableByte [2] a)
  -- answers: every register, the bytes outside of the stack that the code may read, and the stack, by its place
  let outside := (regionBytes (ClaimFile.unmoved c) ⟨r, fun _ => 0#8⟩).filter fun a => !decide (S.Has a) && !isMoved a
  let parts := (c.calls.map (·.memory.length)).foldl max 0
  let sizes := (c.calls.flatMap fun g => g.memory.map (·.size)).foldl max 0
  let replies := (List.range (c.calls.length.max 1 * 4)).map fun call =>
    { registers := allRegs.map fun i =>
        (i, if c.calls.any (i ∈ ·.addressResults) then address [3, call, i.toNat] else value [3, call, i.toNat])
      bytes := movedBytes.map (fun a => (a, variableByte [4, call] a)) ++
        (outside ++ (List.range (S.high - S.low)).map (BitVec.ofNat 32)).map fun a => (a, byteOf [4, call, a.toNat])
      parts := (List.range parts).flatMap fun j => (List.range sizes).map fun n =>
        ((j, n), byteOf [5, call, j, n]) : Reply }
  return { stack := S, registers, bytes := memory, replies }

/--
Answers without an end, made from a seed. For half of the seeds each call answers other numbers. For the others all
calls up to some call answer the same numbers, and those behind it zeros, or the other way round, because the answers
often decide when a loop ends.
-/
def guess (pool : Array Word) (seed call : Nat) : Answer :=
  let turn := seed / 4 % 33
  let some' (key : List Nat) : Word := let v := pick pool true (seed :: key); if v = 0#32 then 1#32 else v
  let value (key : List Nat) : Word := match seed % 4 with
    | 0 => pick pool false (seed :: call :: key)
    | 1 => pick pool true (seed :: call :: key)
    | 2 => if call < turn then some' key else 0#32
    | _ => if call < turn then 0#32 else some' key
  { register := fun i => value [3, i.toNat]
    byte := fun a => (value [4, a.toNat]).setWidth 8
    part := fun j n => (value [5, j, n]).setWidth 8 }

/-- The example with other numbers in the arguments, near to those that it has. All meet the conditions. -/
def Example.near (c : Variables.Claim) (e : Example) : List Example :=
  c.function.args.flatMap fun i => [1#32, 2#32, 3#32, 4#32].flatMap fun d => [d, -d].filterMap fun d =>
    let e := { e with registers := e.registers.map fun (j, v) => (j, if i = j then v + d else v) }
    if e.ready c then some e else none

/-! ## Simpler examples -/

/--
Leaves out entries of a list as long as `keeps` holds: first all, then halves, quarters and so on, and at last single
ones.
-/
private def shorten {m : Type → Type} [Monad m] {α : Type} (keeps : List α → m Bool) (xs : List α) :
    m (List α) := do
  if ← keeps [] then return []
  let mut kept := xs
  let mut size := xs.length / 2
  while size > 0 do
    let mut i := 0
    while i < kept.length do
      let without := kept.take i ++ kept.drop (i + size)
      if ← keeps without then kept := without else i := i + size
    size := size / 2
  return kept

/-- Entries with the value zero say nothing: a missing entry is zero. -/
private def nonzero {α β : Type} [BEq β] (zero : β) (xs : List (α × β)) : List (α × β) :=
  xs.filter (·.2 != zero)

/--
The example with as few numbers as `holds` needs, for an example for which it is true. The stack stays as it is,
because answers depend on it. If `holds` says no although it could say yes, more numbers stay.
-/
private def simplifyBy {m : Type → Type} [Monad m] (holds : Example → m Bool) (e : Example) : m Example := do
  let mut e := { e with
    registers := nonzero 0#32 e.registers, bytes := nonzero 0#8 e.bytes,
    replies := e.replies.map fun r => ({ registers := nonzero 0#32 r.registers, bytes := nonzero 0#8 r.bytes,
                                          parts := nonzero 0#8 r.parts } : Reply) }
  -- often the difference comes from registers alone, and one run shows that
  let registersOnly := { e with bytes := [], replies := [] }
  if ← holds registersOnly then e := registersOnly
  -- calls after the last one that matters answer zeros
  let mut count := e.replies.length
  while count > 0 do
    let shorter := { e with replies := e.replies.take (count - 1) }
    if ← holds shorter then count := count - 1 else break
  e := { e with replies := e.replies.take count }
  -- the registers `ra` and `sp` stay, so the stack still fits
  let fixed := e.registers.filter fun (i, _) => i == 1#5 || i == 2#5
  let others := e.registers.filter fun (i, _) => i != 1#5 && i != 2#5
  let first := e
  e := { e with registers := fixed ++ (← shorten (fun rs => holds { first with registers := fixed ++ rs }) others) }
  let second := e
  e := { e with bytes := ← shorten (fun bs => holds { second with bytes := bs }) e.bytes }
  for k in [:e.replies.length] do
    let before := e
    let reply := e.replies[k]!
    let with' (r : Reply) : Example := { before with replies := before.replies.set k r }
    let registers ← shorten (fun rs => holds (with' { reply with registers := rs })) reply.registers
    let reply := { reply with registers }
    let bytes ← shorten (fun bs => holds (with' { reply with bytes := bs })) reply.bytes
    let reply := { reply with bytes }
    let parts ← shorten (fun ps => holds (with' { reply with parts := ps })) reply.parts
    e := with' { reply with parts }
  return e

/-- The example with as few numbers as `holds` needs, however long that takes -/
def simplifyWhile (holds : Example → Bool) (e : Example) : Example :=
  Id.run <| simplifyBy (fun e => pure (holds e)) e

/--
The same up to this time of `IO.monoMsNow`. If the runs are so long that it is not enough, the example has more numbers
than it needs.
-/
private def simplifyUntil (deadline : Nat) (holds : Example → Bool) (e : Example) : IO Example :=
  simplifyBy (fun e => do if (← IO.monoMsNow) ≥ deadline then return false else return holds e) e

/-- The example with as few numbers as the check needs, or with more if the time in milliseconds is not enough -/
def simplify (c : Variables.Claim) (e : Example) (milliseconds : Nat) : IO Example := do
  simplifyUntil ((← IO.monoMsNow) + milliseconds) (·.holds c) e

/-- The same for a difference that perhaps does not count: it stays at the same place. -/
def simplifyPerhaps (c : Variables.Claim) (e : Example) (d : Difference) (milliseconds : Nat) :
    IO (Example × Difference) := do
  let same (e : Example) := match compare c e.input e.answer with
    | some d' => d'.place == d.place && d'.call == d.call && e.ready c && !e.holds c
    | none => false
  let e ← simplifyUntil ((← IO.monoMsNow) + milliseconds) same e
  return (e, (compare c e.input e.answer).getD d)

/-! ## What an example shows -/

private def hex (w : Word) : String := s!"0x{w.toHex}"

private def byteHex (b : BitVec 8) : String := s!"0x{b.toHex}"

private def regText (i : Reg) : String := ClaimFile.regName i

/-- A number of the left side, with that of the right side if it is another one -/
private def both (left right : String) : String :=
  if left == right then left else s!"{left} on the left and {right} on the right"

/-- An address on the left, with that of the same byte on the right -/
private def placeOf (V : List Variables.Variable) (a : Word) : String :=
  both (hex a) (hex (VariableCheck.across V a))

/-- The registers and memory at the start, in words -/
def Example.inputText (c : Variables.Claim) (e : Example) : String :=
  let s := e.state
  let t := VariableCheck.acrossState c s
  let regs := (e.registers.filter (·.2 != 0#32)).map fun (i, v) => s!"{regText i} = {both (hex v) (hex (t.regs i))}"
  let bytes := (e.bytes.filter (·.2 != 0#8)).map fun (a, b) =>
    s!"the byte at {placeOf c.variables a} = {both (byteHex b) (byteHex (t.mem (VariableCheck.across c.variables a)))}"
  ", ".intercalate (regs ++ ["all other registers 0"] ++ bytes ++
    [if bytes.isEmpty then "all memory 0" else "all other memory 0"])

/-- What one call answers, in words. `none` if it answers only zeros. -/
def replyText (V : List Variables.Variable) (f : Option Variables.Function) (S : Stack) (r : Reply) : Option String :=
  let answer := r.answer
  let there := VariableCheck.acrossAnswer V (f.getD { name := "", left := 0, right := 0, args := [], results := [] }) answer
  let regs := (r.registers.filter (·.2 != 0#32)).map fun (i, v) =>
    s!"{regText i} = {both (hex v) (hex (there.register i))}"
  let bytes := (r.bytes.filter (·.2 != 0#8)).map fun (a, b) =>
    if a.toNat < S.high - S.low then
      s!"the byte at {hex a}, and at {hex (a + .ofNat 32 S.low)} where the stack is free or scratch, = {byteHex b}"
    else s!"the byte at {placeOf V a} = {both (byteHex b) (byteHex (there.byte (VariableCheck.across V a)))}"
  let parts := (r.parts.filter (·.2 != 0#8)).map fun ((j, n), b) =>
    s!"byte {n} of the part number {j + 1} = {byteHex b}"
  let all := regs ++ bytes ++ parts
  if all.isEmpty then none else some (", ".intercalate all)

private def placeText (left right : Option String) : String :=
  s!"{left.getD "returns"} on the left and {right.getD "returns"} on the right"

/-- The runs that show the difference, or the runs on one stack if there is none -/
private def shownRuns (c : Variables.Claim) (e : Example) : Run × Run × Option Stack :=
  match trial c e.input e.answer with
  | some s => (s.left, s.right, s.moved)
  | none => let both := runs c e.input e.answer; (both.left, both.right, none)

/-- Where the two sides differ, in words -/
def differenceText (c : Variables.Claim) (e : Example) (d : Difference) : String :=
  let (left, right, moved) := shownRuns c e
  let at' := match d.call with | some k => s!"At call {k}" | none => "At the end"
  let event (r : Run) (k : Nat) : Option Event := r.calls[k - 1]?
  let values : Option (Fast.Values × Fast.Values × Fast.Memory × Fast.Memory) := match d.call with
    | some k => match event left k, event right k with
      | some l, some r => some (l.values, r.values, l.memory, r.memory)
      | _, _ => none
    | none => match left.stop, right.stop with
      | .returned _ l lm, .returned _ r rm => some (l, r, lm, rm)
      | _, _ => none
  let text := match d.place, values with
    | .function l r, _ =>
      let side (name : Option String) := match name with | some g => s!"calls {Show.printable g}" | none => "returns"
      s!"{at'} the left side {side l} and the right side {side r}."
    | .register i, some (l, r, _, _) =>
      s!"{at'}, {regText i} is {hex (Fast.get l i)} on the left and {hex (Fast.get r i)} on the right."
    | .byte a b, some (_, _, lm, rm) =>
      s!"{at'}, the byte at {hex a} on the left is {byteHex (byteAt lm a)}, and the byte at {hex b} on the " ++
        s!"right is {byteHex (byteAt rm b)}."
    | .word a b, some (_, _, lm, rm) =>
      s!"{at'}, the word at {hex a} on the left is {hex (readMem (byteAt lm) a 4)}, and the word at {hex b} on the " ++
        s!"right is {hex (readMem (byteAt rm) b 4)}."
    | .word a b, none => s!"{at'}, the word at {hex a} on the left and the word at {hex b} on the right differ."
    | .target, _ => s!"{at'}, the two sides return to other addresses."
    | .register i, none => s!"{at'}, {regText i} differs."
    | .byte a b, none => s!"{at'}, the byte at {hex a} on the left and the byte at {hex b} on the right differ."
    | .conditions, _ => s!"{at'}, the description of the called function covers the call on one side only."
    | .overlap a b, _ => s!"{at'}, the parts that the called function gets share the byte at {hex a} on the " ++
        s!"left and not the byte at {hex b} on the right, or the other way round."
    | .unfinished, _ => s!"{at'}, one side does not get to a call or to its end."
  match moved with
  | some T => text ++ s!" In this run the stack of the right side is from {hex (.ofNat 32 T.low)} up to " ++
      s!"{hex (.ofNat 32 T.high)}, and the stack of the left side from {hex (.ofNat 32 e.stack.low)} up to " ++
      s!"{hex (.ofNat 32 e.stack.high)}."
  | none => text

/-- The lines that the answer shows for an example -/
def Example.lines (c : Variables.Claim) (e : Example) : List String :=
  let calls := e.replies.zipIdx.map fun (r, k) =>
    let called := ((runs c e.input e.answer).left.calls[k]?).map (·.function)
    let name := (called.map Show.named).getD "the function"
    s!"  Call {k + 1}, of {name}, answers " ++
      (replyText c.variables (called.map c.describe) e.stack r).getD "zeros" ++ "."
  let difference := match compare c e.input e.answer with
    | some d => [s!"  {differenceText c e d}"]
    | none => []
  [s!"With {e.inputText c}, and the stack from {hex (.ofNat 32 e.stack.low)} up to {hex (.ofNat 32 e.stack.high)}:"] ++
    calls ++ difference

/-! ## The search -/

/-- What the trials found -/
structure Found where
  /-- an example for which the check holds -/
  shown : Option Example := none
  /-- the first difference that perhaps does not count, and the example that showed it -/
  perhaps : Option (Example × Difference) := none
  /-- how many examples were tried, all with an input that the claim says something about -/
  tried : Nat := 0

/-- Tries examples until the check holds for one or the time in milliseconds runs out. -/
def find (c : Variables.Claim) (milliseconds : Nat) (trials : Nat := 2000) : IO Found := do
  let deadline := (← IO.monoMsNow) + milliseconds
  let pool := numbers c
  let mut found : Found := {}
  for seed in [:trials] do
    if (← IO.monoMsNow) > deadline && seed > 0 then break
    let e := Example.ofSeed c pool seed
    if !e.ready c then continue
    found := { found with tried := found.tried + 1 }
    match compare c e.input e.answer with
    | some d =>
      if d.counts && e.holds c then return { found with shown := some e }
      if found.perhaps.isNone then found := { found with perhaps := some (e, d) }
    | none => pure ()
  return found

/-- Which part of `Function.Ready` does not hold for a call with these registers, in words -/
private def notReady (f : Calls.Function) (S : Stack) (values : Fast.Values) : String :=
  let r := regsOf values
  let sp := Fast.get values 2#5
  let value (i : Reg) := s!"{regText i} is {hex (Fast.get values i)}"
  if sp.toNat % 16 != 0 then s!"sp is {hex sp}, which is not a multiple of 16"
  else if S.low + f.stack > sp.toNat then s!"sp is {hex sp}, and there are fewer than {f.stack} bytes of stack below it"
  else if sp.toNat > S.high then s!"sp is {hex sp}, which is above the stack"
  else match f.assume.find? (fun cond => !decide (cond.Holds r)) with
    | some cond =>
      let reg := match cond with
        | .eq i _ | .below i _ | .multipleOf i _ | .signed i _ => s!", as {value i}"
        | .apart .. => ""
      s!"the condition {Show.condition cond} does not hold{reg}"
    | none => "a part of its memory is in the free stack below sp, or a part found from sp is not in the stack"

/--
The first call that a description does not cover, or the first side that does not return to a multiple of four,
in words. Up to the call `k`, or to the end.
-/
private def uncovered (S : Stack) (k : Option Nat) (left right : Run) : Option String :=
  let upTo (r : Run) := match k with | some k => r.calls.take k | none => r.calls
  let call := ((upTo left).zipIdx.map (·, "left") ++ (upTo right).zipIdx.map (·, "right")).filter (!·.1.1.ready)
    |>.mergeSort (fun a b => a.1.2 ≤ b.1.2) |>.head?
  match call with
  | some ((event, n), side) =>
    some (s!"At call {n + 1} on the {side} side, the description of {Show.named event.function} does not cover the " ++
      s!"call: {notReady event.function S event.values}. Only calls that the descriptions cover count.")
  | none =>
    let misaligned (side : String) : Stop → Option String
      | .returned target .. => if target &&& 3#32 != 0#32 then
          some s!"The {side} side returns to {hex target}, which is not a multiple of four." else none
      | _ => none
    (misaligned "left" left.stop).orElse fun _ => misaligned "right" right.stop

/-- The value of a register at the call `k`, or at the end, on each side -/
private def registerAt (k : Option Nat) (left right : Run) (i : Reg) : Option (Word × Word) :=
  match k with
  | some k => match left.calls[k - 1]?, right.calls[k - 1]? with
    | some l, some r => some (Fast.get l.values i, Fast.get r.values i)
    | _, _ => none
  | none => match left.stop, right.stop with
    | .returned _ l _, .returned _ r _ => some (Fast.get l i, Fast.get r i)
    | _, _ => none

/-- Why a difference that shows up only with the two stacks at different places does not count, in words -/
private def movedText (S T : Stack) (d : Difference) (called : Option Calls.Function) (left right : Run) : String :=
  let another := "which is another number when the two stacks are at different places"
  let shift : Word := .ofNat 32 T.low - .ofNat 32 S.low
  let address (i : Reg) := match registerAt d.call left right i with
    | some (l, r) => S.low ≤ l.toNat && l.toNat ≤ S.high && r == l + shift
    | none => false
  let notShown := "Code that shows such an address is not equivalent, but a difference that counts needs the two " ++
    "stacks at one place, where none shows."
  match d.place, called with
  | .register i, some g =>
    if !address i then "It shows up only with the stack of the right side at another place."
    else
      let field := if i ∈ g.args then some "arguments" else if i ∈ g.mayRead then some "mayRead" else none
      match field with
      | some field => s!"{regText i} holds an address in the stack, {another}, so it cannot be in `{field}` " ++
          s!"of {Show.named g}: leave it out of `{field}`, and name the memory at that address in `memory`."
      | none => s!"{regText i} holds an address in the stack, {another}. {notShown}"
  | .register i, none =>
    if address i then s!"{regText i} holds an address in the stack, {another}. {notShown}"
    else "It shows up only with the stack of the right side at another place."
  | .byte .., _ => s!"The code stores an address in the stack where it counts, {another}. {notShown}"
  | _, _ => "It shows up only with the stack of the right side at another place."

/-- Why a difference between two addresses perhaps does not count, in words. `none` if there is another reason. -/
private def nearText (c : Variables.Claim) (d : Difference) (called : Option Calls.Function) (left right : Run) :
    Option String :=
  let near (v w : Word) : Option String :=
    if v != w && decide (Variables.Near c.variables v w) then
      some ("Both are the address just behind the end of a variable. The byte there can be another one on each side, " ++
        "so the two are not the same, and they are not two addresses that are different for certain.")
    else none
  let memories := match d.call with
    | some k => match left.calls[k - 1]?, right.calls[k - 1]? with
      | some l, some r => some (byteAt l.memory, byteAt r.memory)
      | _, _ => none
    | none => match left.stop, right.stop with
      | .returned _ _ l, .returned _ _ r => some (byteAt l, byteAt r)
      | _, _ => none
  match d.place, memories with
  | .register i, _ =>
    let address := match called with
      | some g => (c.describe g).addressAtCall i
      | none => c.function.addressAtReturn i
    if address then (registerAt d.call left right i).bind fun (l, r) => near l r else none
  | .word a b, some (l, r) => near (readMem l a 4) (readMem r b 4)
  | .byte a b, some (l, r) =>
    if !decide (Variables.InVariable c.variables a) && decide (Variables.UnmarkedAddress c.variables l r a b) then
      some ("The byte is in a word that holds the address of the same place in a variable on each side, and a claim " ++
        "can name such a word only in a variable.")
    else none
  | _, _ => none

/-- Why a difference that the trials found perhaps does not count, in words -/
def perhapsText (c : Variables.Claim) (e : Example) (d : Difference) : String :=
  let (left, right, moved) := shownRuns c e
  let called : Option Calls.Function := d.call.bind fun k => (left.calls[k - 1]?).map (·.function)
  let other := match d.place, called with
    | .register i, some g =>
      if i ∈ g.mayRead then s!"{Show.named g} perhaps reads {regText i}: only a register that it reads for certain counts."
      else s!"Only registers that {Show.named g} reads for certain count at the call."
    | .byte .., some g | .word .., some g => s!"Only bytes of the parts that {Show.named g} reads count at the call, and only while both " ++
      "stacks are at the same place."
    | .function .., _ => "A description does not cover the call, or the side that returns does not return to a " ++
      "multiple of four."
    | .target, _ => "A side does not return to a multiple of four."
    | .conditions, _ => "Only calls that the descriptions cover count."
    | .overlap .., _ => "The called function can tell the two calls apart only by where its parts are."
    | .unfinished, _ => "A side that does not get to a call or to its end shows no difference."
    | _, _ => "It is not one of the differences that count."
  let why := match moved with
    | some T => movedText e.stack T d called left right
    | none => (uncovered e.stack d.call left right <|> nearText c d called left right).getD other
  s!"With {e.inputText c}, the trial runs differ, and the difference perhaps does not count. " ++
    s!"{differenceText c e d} {why}"

/-- The registers of an example as Lean source -/
def Example.registersSource (e : Example) : String :=
  "fun i => " ++ String.join (e.registers.map fun (reg, value) =>
    s!"if i = {Challenge.reg reg} then {Challenge.word value} else ") ++ "0#32"

/-- The module with the check that the proof makes. It has the theorem `different_of_check`. -/
private def checker (c : Variables.Claim) : String :=
  if ClaimFile.moved c then "Matchmark.Prove.VariableCheck" else "Matchmark.Prove.CallCheck"

/-- The proof of `Different` for an example -/
def Example.proof (c : Variables.Claim) (e : Example) : String :=
  let regs := e.registersSource
  let mem := "fun a => " ++ String.join (e.bytes.map fun (address, byte) =>
    s!"if a = {Challenge.word address} then 0x{byte.toHex}#8 else ") ++ "0#8"
  let pairList {α β : Type} (left : α → String) (right : β → String) (xs : List (α × β)) :=
    Challenge.list (fun (a, b) => s!"({left a}, {right b})") xs
  let reply (r : Reply) :=
    s!"\{ registers := {pairList Challenge.reg Challenge.word r.registers}, " ++
    s!"bytes := {pairList Challenge.word (fun b => s!"0x{b.toHex}#8") r.bytes}, " ++
    s!"parts := {pairList (fun (j, n) => s!"({j}, {n})") (fun b => s!"0x{b.toHex}#8") r.parts} }"
  "  set_option maxHeartbeats 0 in\n" ++
    s!"  exact {checker c}.different_of_check " ++
    s!"(S := ⟨{e.stack.low}, {e.stack.high}⟩) (s := ⟨{regs}, {mem}⟩) (n := {steps})\n" ++
    s!"    (answers := ({Challenge.list reply e.replies} : List Matchmark.Prove.CallRuns.Reply).map " ++
    "Matchmark.Prove.CallRuns.Reply.answer)\n    (by decide +kernel)"

/-- Writes and compiles the proof for an example. -/
def prove (w : Workshop) (c : Variables.Claim) (e : Example) (seconds : Nat) : IO (Except String System.FilePath) := do
  unless e.holds c do return .error "this example does not show a difference"
  w.try (seconds := seconds) {
    verdict := .different
    imports := [checker c]
    proof := e.proof c }

end Matchmark.Prove.CallDifferent
