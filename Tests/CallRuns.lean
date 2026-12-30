/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallRuns
import Std.Data.HashMap
import Tests.Code

/-!
# Tests of trial runs of code with calls

The pairs of `docs/design/calls.md`, with the machine code of `Tests/Calls.lean`, claims for the differences that
count and those that perhaps do not, what a made-up answer may change, and runs beside `Side.follow`.
-/

set_option autoImplicit false

namespace Tests.CallRuns

open Matchmark RV32 Matchmark.Calls Matchmark.Prove Tests.Code
open Matchmark.Prove.CallRuns (Answer Difference Event madeUp byteAt)

/-! ## Made-up answers -/

/-- A function with parts of every use: on the stack, two of them in part on top of each other, and behind `a0` -/
private def all : Function :=
  { name := "g", left := 0x3000#32, right := 0x4000#32, args := [10#5], results := [10#5, 9#5], stack := 32,
    memory := [⟨10#5, 0#32, 4, .write⟩, ⟨2#5, 0#32, 4, .read⟩, ⟨2#5, 4#32, 4, .write⟩, ⟨2#5, 8#32, 4, .fill⟩,
      ⟨2#5, 12#32, 4, .scratch⟩, ⟨2#5, 14#32, 4, .read⟩, ⟨2#5, 16#32, 8, .read⟩, ⟨2#5, 20#32, 4, .write⟩] }

private def room : Stack := ⟨0x7000, 0x8000⟩

/-- Registers with this stack pointer, a number of its own in each other register, and 0x9000 in `a0` -/
private def registers (sp : Word) : Regs :=
  fun i => if i = 2#5 then sp else if i = 10#5 then 0x9000#32 else .ofNat 32 (1000 + i.toNat)

private def addresses (first count : Nat) : List Word := (List.range' first count).map (.ofNat 32)

/-- What one made-up answer does to two calls whose stack pointers differ. All but the last checks are `Answers`. -/
private def answers (seed : Nat) : List Result :=
  let answer := madeUp seed 0
  let l := registers 0x7f00#32
  let r := registers 0x7e00#32
  let before (a : Word) : BitVec 8 := .ofNat 8 a.toNat
  let afterL (a : Word) := answer.byteAfter all room l a (before a)
  let afterR (a : Word) := answer.byteAfter all room r a (before a)
  let outside := addresses 0x9000 64 ++ addresses 0x6fc0 64 ++ addresses 0x8000 64
  let places := addresses 0x7000 0x1000 ++ outside
  let regs := (List.range 32).map (BitVec.ofNat 5)
  let among (q : Regs) (a : Word) : List Memory := all.memory.filter fun p => decide ((p.region q).Has a 1)
  let stays (q : Regs) (a : Word) := decide (room.Has a) && !decide (room.Free q a) &&
    (among q a).all (·.use == .read)
  let leftover (q : Regs) (a : Word) := (decide (room.Free q a) || !(among q a).isEmpty) &&
    (among q a).all (·.use == .scratch)
  let partners (p : Memory) : List (Word × Word) :=
    (List.range p.size).map fun n => ((p.region l).base + .ofNat 32 n, (p.region r).base + .ofNat 32 n)
  [check "protected registers stay" (regs.all fun i => i ∉ kept || i ∈ all.results ||
      (answer.registerAfter all l i == read l i || i == 0#5) && (answer.registerAfter all r i == read r i || i == 0#5)),
    check "both sides get the same numbers in the results and in the registers that are not protected"
      (regs.all fun i => i ∈ kept && i ∉ all.results || answer.registerAfter all l i == answer.registerAfter all r i),
    check "a result changes" (answer.registerAfter all l 10#5 != 0x9000#32),
    check "a protected result changes" (answer.registerAfter all l 9#5 != read l 9#5),
    check "a register that is not protected changes" (answer.registerAfter all l 5#5 != read l 5#5),
    check "the stack of the caller stays, except for what the function writes to"
      (places.all fun a => (!stays l a || afterL a == before a) && (!stays r a || afterR a == before a)),
    check "the parts hold the same on both sides" ((all.memory.filter (·.use != .scratch)).all fun p =>
      (partners p).all fun (a, b) => afterL a == afterR b),
    check "memory outside of the stack is the same on both sides" (outside.all fun a => afterL a == afterR a),
    check "what is left over is the same on both sides at the same address"
      (places.all fun a => !(leftover l a && leftover r a) || afterL a == afterR a),
    check "memory outside of the stack changes" ((addresses 0x9100 16).any fun a => afterL a != before a),
    check "memory below the stack pointer changes" ((addresses 0x7d00 16).any fun a => afterL a != before a),
    check "each part that the function writes to changes"
      ((all.memory.filter (·.use != .read)).all fun p => (partners p).any fun (a, _) => afterL a != before a),
    check "the next call answers something else"
      ((madeUp seed 1).byte 0x9100#32 != answer.byte 0x9100#32 ||
        (madeUp seed 1).register 10#5 != answer.register 10#5)]

/-! ## Claims -/

/-- The function that is compared. Its code starts at 0x1000 on the left and at 0x2000 on the right. -/
private def f : Function :=
  { name := "f", left := 0x1000#32, right := 0x2000#32, args := [], results := [], stack := 64 }

private def g : Function :=
  { name := "g", left := 0x3000#32, right := 0x4000#32, args := [], results := [], stack := 32 }

private def h : Function :=
  { name := "h", left := 0x3100#32, right := 0x4100#32, args := [], results := [], stack := 32 }

private def claim (f : Function) (left right : List Word) (calls : List Function) : Calls.Claim :=
  ⟨f, [⟨0x1000#32, left⟩], [⟨0x2000#32, right⟩], calls⟩

/-- One call of `f`: the return address is 0x100, the stack pointer 0x7f00, and `a0` holds 0x9000. -/
private def input : CallRuns.Input := { registers := [(ra, 0x100#32), (sp, 0x7f00#32), (a0, 0x9000#32)] }

private def ret : Word := 0x00008067#32

/-- A stack frame, these instructions, a call of the function at `to`, those instructions and the return -/
private def around (first to : Nat) (before : List Word) (after : List Word := []) : List Word :=
  [addi sp sp (-16), sw ra 12 sp] ++ before ++ [call first (2 + before.length) to] ++ after ++
    [lw ra 12 sp, addi sp sp 16, ret]

/-- Both sides call `g` between these instructions. -/
private def calling (f g : Function) (left right : List Word) (after : List Word × List Word := ([], [])) :
    Calls.Claim :=
  claim f (around 0x1000 0x3000 left after.1) (around 0x2000 0x4000 right after.2) [g]

/-! ## The pairs of the design -/

private def otherOrder : Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x0f4020ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x0f8020ef#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [g, h]

private def leftOut : Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32] [0x00008067#32] [g]

private def gVariable : Function := { g with memory := [⟨a0, 0#32, 4, .write⟩] }

private def gArgument : Function := { g with memory := [⟨sp, 0#32, 4, .scratch⟩] }

private def otherVariable : Calls.Claim :=
  let code (number : Word) := [0xfe010113#32, 0x00112e23#32, number, 0x00f12623#32, 0x00c10513#32, 0x7ed010ef#32,
    0x01c12083#32, 0x02010113#32, 0x00008067#32]
  claim f (code 0x00500793#32) (code 0x00700793#32) [gVariable]

private def otherArgument : Calls.Claim :=
  let code (number : Word) := [0xfe010113#32, 0x00112e23#32, number, 0x00f12023#32, 0x7f1010ef#32, 0x01c12083#32,
    0x02010113#32, 0x00008067#32]
  claim f (code 0x00500793#32) (code 0x00700793#32) [gArgument]

private def movedLoad : Calls.Claim := claim { f with results := [a0] }
  [0xfe010113#32, 0x00112e23#32, 0x00812c23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x7e9010ef#32,
    0x00c12403#32, 0x00040513#32, 0x01c12083#32, 0x01812403#32, 0x02010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00812c23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x00c12403#32,
    0x7e5010ef#32, 0x00040513#32, 0x01c12083#32, 0x01812403#32, 0x02010113#32, 0x00008067#32]
  [gVariable]

private def belowTheStack : Calls.Claim := claim { f with args := [a1], results := [a0] }
  [0xff010113#32, 0x00112623#32, 0x00b12423#32, 0xfeb12e23#32, 0x7f1010ef#32, 0x00812503#32, 0x00c12083#32,
    0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00b12423#32, 0xfeb12e23#32, 0x7f1010ef#32, 0xffc12503#32, 0x00c12083#32,
    0x01010113#32, 0x00008067#32]
  [g]

private def otherCode : Calls.Claim :=
  let code := [0xff010113#32, 0x00112623#32, 0x00100513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  ⟨{ f with results := [a0] },
    [⟨0x1000#32, code⟩, ⟨0x3000#32, [0x00150513#32, 0x00008067#32]⟩],
    [⟨0x2000#32, code⟩, ⟨0x4000#32, [0x00250513#32, 0x00008067#32]⟩], []⟩

private def unaligned : Calls.Claim :=
  let code := [0xff810113#32, 0x00112223#32, 0x7f9010ef#32, 0x00412083#32, 0x00810113#32, 0x00008067#32]
  claim f code code [g]

private def twice : Calls.Claim := claim { f with args := [a0], results := [a0] }
  [0xff010113#32, 0x00112623#32, 0x00151513#32, 0x7f5010ef#32, 0x00c12083#32, 0x00150513#32, 0x01010113#32,
    0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00150513#32, 0x01c12083#32, 0x02010113#32,
    0x00008067#32]
  [{ g with args := [a0], results := [a0] }]

/-! ## What the comparison says -/

private def counts (call : Option Nat) (place : CallRuns.Place) : Option Difference := some ⟨true, call, place⟩

private def perhaps (call : Option Nat) (place : CallRuns.Place) : Option Difference :=
  some ⟨false, call, place⟩

private def overlapping : Calls.Claim :=
  calling { f with memory := [⟨a0, 0#32, 4, .read⟩, ⟨a0, 8#32, 4, .read⟩] }
    { g with memory := [⟨a0, 0#32, 4, .read⟩, ⟨a1, 0#32, 4, .read⟩] } [addi a1 a0 0] [addi a1 a0 8]

/-- `f` may write four bytes at `a0`. -/
private def writes : Function := { f with memory := [⟨a0, 0#32, 4, .write⟩] }

/-- `li a1, value` -/
private def li (value : Int) : Word := addi a1 zero value

private def gArgumentOf (use : Use) : Function := { g with memory := [⟨sp, 0#32, 4, use⟩] }

/-- Each claim with what trial runs from `input` have to say about it -/
private def expected : List (String × Calls.Claim × Option Difference) := [
  -- the pairs of the design
  ("`g(2 * x) + 1`, with a shift and with an addition", twice, none),
  ("`g(); h();` and `h(); g();`", otherOrder, counts (some 1) (.function (some "g") (some "h"))),
  ("`g();` and nothing", leftOut, counts (some 1) (.function (some "g") none)),
  ("another number behind a pointer", otherVariable, counts (some 1) (.byte 0x7eec#32 0x7eec#32)),
  ("another number on the stack", otherArgument, counts (some 1) (.byte 0x7ee0#32 0x7ee0#32)),
  ("a load that moves over a call", movedLoad, counts none (.register a0)),
  ("a number below the stack pointer", belowTheStack, counts none (.register a0)),
  ("other code in a called function", otherCode, counts none (.register a0)),
  ("a stack pointer that is no multiple of 16, the same code", unaligned, none),
  -- the edges of the definitions
  ("another number in an argument on the stack that the function overwrites",
    claim { f with stack := 16, memory := [⟨sp, 0#32, 4, .scratch⟩] } [addi t0 zero 1, sw t0 0 sp, ret] [ret] [], none),
  ("another number in a `scratch` part",
    claim { f with memory := [⟨a0, 0#32, 4, .scratch⟩] } [addi t0 zero 1, sw t0 0 a0, ret] [ret] [], none),
  ("an address in the stack as an argument", calling f { g with args := [a0] } [addi a0 sp 0] [addi a0 sp 0],
    perhaps (some 1) (.register a0)),
  ("an address in the stack as a result",
    claim { f with results := [a0] } [addi a0 sp 0, ret] [addi a0 sp 0, ret] [], perhaps none (.register a0)),
  ("an address in the stack in memory", calling writes g [sw sp 0 a0] [sw sp 0 a0],
    perhaps (some 1) (.byte 0x9003#32 0x9003#32)),
  ("an address in a stack frame of another size",
    claim { f with results := [a0] } [addi sp sp (-16), addi a0 sp 0, addi sp sp 16, ret]
      [addi sp sp (-32), addi a0 sp 0, addi sp sp 32, ret] [], counts none (.register a0)),
  ("one address for two parts", overlapping, perhaps (some 1) (.overlap 0x9000#32 0x9008#32)),
  -- at a call
  ("another number in an argument", calling f { g with args := [a1] } [li 1] [li 2],
    counts (some 1) (.register a1)),
  ("another number in a register that is perhaps read", calling f { g with mayRead := [a1] } [li 1] [li 2],
    perhaps (some 1) (.register a1)),
  ("another number in `gp`", calling f g [addi 3 zero 1] [], perhaps (some 1) (.register 3)),
  ("another number in `tp`", calling f g [addi 4 zero 1] [], perhaps (some 1) (.register 4)),
  ("another number in a register that the description does not name", calling f g [li 1] [li 2], none),
  ("another number in memory that the description does not name",
    calling writes g [li 1, sw a1 0 a0] [li 2, sw a1 0 a0], perhaps (some 1) (.byte 0x9000#32 0x9000#32)),
  ("memory that only one side writes to before a call", calling writes g [li 1, sw a1 0 a0] [],
    perhaps (some 1) (.byte 0x9000#32 0x9000#32)),
  ("another number in the last byte of a part", calling f (gArgumentOf .read) [li 1, sb a1 3 sp] [li 2, sb a1 3 sp],
    counts (some 1) (.byte 0x7ef3#32 0x7ef3#32)),
  ("another number in a `fill` part before the call",
    calling f (gArgumentOf .fill) [li 1, sw a1 0 sp] [li 2, sw a1 0 sp], none),
  ("a `fill` part is read after the call", calling { f with results := [a0] } (gArgumentOf .fill) [] []
    ([lw a0 0 sp], [lw a0 0 sp]), none),
  ("a call that only one side may make", claim f (around 0x1000 0x3000 []) (around 0x2000 0x4000 [] |>.set 0
    (addi sp sp (-24))) [g], perhaps (some 1) .conditions),
  ("a difference after a call that the description does not cover",
    calling { f with results := [a0] } { g with assume := [.eq a0 0#32] } [] [] ([li 1, addi a0 a1 0],
      [li 2, addi a0 a1 0]), perhaps none (.register a0)),
  ("a difference after a function that never returns",
    calling { f with results := [a0] } { g with returns := false } [] [] ([addi a0 zero 1], [addi a0 zero 2]), none),
  -- at the end
  ("another protected register", claim f [addi s1 zero 1, ret] [ret] [], counts none (.register s1)),
  ("another register that neither is protected nor a result", claim f [li 1, ret] [ret] [], none),
  ("another number in memory when the function returns", claim writes [li 1, sw a1 0 a0, ret]
    [li 2, sw a1 0 a0, ret] [], counts none (.byte 0x9000#32 0x9000#32)),
  ("another return address", claim f [ret] [addi ra ra 4, ret] [], counts none .target),
  ("a return address that is no multiple of four", claim f [ret] [addi ra ra 2, ret] [], perhaps none .target),
  ("a side that never returns", claim f [ret] [jump 0] [], perhaps none .unfinished),
  ("both sides do what the model does not cover", claim f [0#32] [0#32] [], none),
  ("a call where the other side does not return", claim f (around 0x1000 0x3000 []) [jump 0] [g],
    perhaps (some 1) .unfinished)]

/-- Memory that has another number in each byte -/
private def numbered (place : Word) : Word := place * 0x01010101#32 + 0x03020100#32

private def said : List Result :=
  [1, 2, 3].flatMap fun seed => expected.map fun (label, c, difference) =>
    let found := CallRuns.compare c input (madeUp seed) 1000
    check s!"{label}: {repr found}" (found == difference)

/-! ## What a run keeps -/

private def kept' : List Result :=
  let both := CallRuns.runs otherVariable input (madeUp 1)
  let bytes := both.left.calls.map (·.bytes input.stack)
  let outside := (CallRuns.runs (calling writes { g with args := [a1], mayRead := [a2] } [li 1, sw a1 0 a0] [])
    input (madeUp 1)).left.calls
  [check s!"the bytes of the named parts count: {repr bytes}"
      (bytes == [[(0x7eec#32, 5#8), (0x7eed#32, 0#8), (0x7eee#32, 0#8), (0x7eef#32, 0#8)]]),
    check "the registers that count are the arguments, those that are perhaps read, `gp` and `tp`"
      (outside.map (·.registers) == [[(a1, 1#32), (a2, 0#32), (3, 0#32), (4, 0#32)]]),
    check "memory outside of the stack that the code stored to counts"
      (outside.map (·.bytes input.stack) ==
        [[(0x9000#32, 1#8), (0x9001#32, 0#8), (0x9002#32, 0#8), (0x9003#32, 0#8)]]),
    check "with other numbers in memory, one address for two parts counts"
      (CallRuns.compare overlapping { input with memory := numbered } (madeUp 1) ==
        counts (some 1) (.byte 0x9000#32 0x9008#32))]

/-! ## Runs beside `Side.follow` -/

/-- All addresses that the made-up code can get to, and some around them -/
private def places : List Word := addresses 0x7e80 0x100 ++ addresses 0x9000 32 ++ addresses 0xa000 32

/-- The state with its registers and the bytes at `places` worked out, so that the next step does not do it again -/
private def settle (s : State) : State :=
  let regs := (Array.range 32).map fun i => s.regs (.ofNat 5 i)
  let bytes : Std.HashMap Word (BitVec 8) := .ofList (places.map fun a => (a, s.mem a))
  ⟨fun i => regs[i.toNat]!, fun a => bytes.getD a 0#8⟩

private def settlePoint : Point → Point
  | .at pc back s => .at pc back (settle s)
  | .call f back s => .call f back (settle s)
  | p => p

/-- The states at the calls and at the end of a run that `Side.follow` does, one step at a time -/
private def followed (side : Side) (S : Stack) (answers : Nat → Function → Answer) :
    Nat → Nat → Point → List State × Option (Word × State)
  | 0, _, _ => ([], none)
  | _, _, .exit e => ([], some (e.target, ⟨e.regs, e.mem⟩))
  | _, _, .stuck => ([], none)
  | n + 1, calls, .at pc back s =>
    followed side S answers n calls (settlePoint (side.follow 1 (.at pc back s)))
  | n + 1, calls, .call f back s =>
    let answer := answers calls f
    let after : State := settle ⟨answer.registerAfter f s.regs,
      fun a => answer.byteAfter f S s.regs a (s.mem a)⟩
    let (states, last) := followed side S answers n (calls + 1) (side.comeBack (read s.regs 1#5) back after)
    (s :: states, last)

private def sameState (values : Fast.Values) (memory : Fast.Memory) (s : State) : Bool :=
  (List.range 32).all (fun i => Fast.get values (.ofNat 5 i) == read s.regs (.ofNat 5 i)) &&
    places.all fun a => byteAt memory a == s.mem a

/-- One side of a run is what `Side.follow` does. -/
private def sameRun (side : Side) (entry : Word) (S : Stack) (start : State) (answers : Nat → Function → Answer)
    (run : CallRuns.Run) : Bool :=
  let (states, last) := followed side S answers 200 0 (.at entry [] start)
  states.length == run.calls.length &&
    (run.calls.zip states).all (fun (event, s) => sameState event.values event.memory s) &&
    match run.stop, last with
    | .returned target values memory, some (target', s) => target == target' && sameState values memory s
    | _, _ => false

/-! ## Made-up code with several calls -/

/-- An instruction, or a call of `g` or `h` -/
private inductive Made where
  | plain (word : Word)
  | callG
  | callH

private def assemble (first gAt hAt : Nat) (code : List Made) : List Word :=
  code.zipIdx.map fun
    | (.plain word, _) => word
    | (.callG, i) => call first i gAt
    | (.callH, i) => call first i hAt

private def pick {α : Type} [Inhabited α] (list : List α) : StateM StdGen α :=
  modifyGet fun generator =>
    let (n, generator) := randNat generator 0 (list.length - 1)
    (list.getD n default, generator)

instance : Inhabited Made := ⟨.callG⟩

/--
`s1` holds the pointer that `f` gets, and the stack has four words that the code may use as it likes. The code stores
at these places from `s1`.
-/
private def instruction (stores : List Int) : StateM StdGen Made := do
  let reg := pick [a0, a1, a2, a3, t0, s0]
  match ← pick (List.range 12) with
  | 0 => return .plain (addi (← reg) (← reg) (← pick [-1, 1, 0x7f]))
  | 1 => return .plain (add (← reg) (← reg) (← reg))
  | 2 => return .plain (slli (← reg) (← reg) (← pick [1, 8, 24]))
  | 3 => return .plain (sw (← reg) (← pick [0, 4, 8, 12]) sp)
  | 4 => return .plain ((← pick [lw, lh, lbu]) (← reg) (← pick [0, 4, 8, 12]) sp)
  | 5 => return .plain ((← pick [sw, sh, sb]) (← reg) (← pick stores) s1)
  | 6 => return .plain ((← pick [lw, lhu, lb]) (← reg) (← pick [0, 4, 8, 12]) s1)
  | 7 => return .plain (branch (← pick [0, 1, 5]) (← reg) (← reg) 8)
  | 8 | 9 => return .callG
  | _ => return .callH

private def body (stores : List Int) : StateM StdGen (List Made) := do
  let middle ← (List.range 14).mapM fun _ => instruction stores
  let start := [addi sp sp (-32), sw ra 28 sp, sw s0 24 sp, sw s1 20 sp, addi s1 a0 0].map Made.plain
  let finish := [addi zero zero 0, lw ra 28 sp, lw s0 24 sp, lw s1 20 sp, addi sp sp 32, ret].map Made.plain
  return start ++ middle ++ finish

private def madeUpClaim (code : List Made) : Calls.Claim :=
  ⟨{ f with args := [a0, a1], results := [a0], memory := [⟨a0, 0#32, 16, .write⟩] },
    [⟨0x1000#32, assemble 0x1000 0x3000 0x3100 code⟩], [⟨0x2000#32, assemble 0x2000 0x4000 0x4100 code⟩],
    [{ g with args := [a0], results := [a0], memory := [⟨sp, 0#32, 4, .write⟩, ⟨sp, 4#32, 4, .scratch⟩] },
      { h with mayRead := [a1], results := [a0, a1], memory := [⟨sp, 8#32, 4, .fill⟩, ⟨sp, 12#32, 4, .read⟩] }]⟩

/--
The same, where `a0` holds the address of a variable, and its third word an address. The fourth word is a constant. `g`
returns an address.
-/
private def movedClaim (code : List Made) : Variables.Claim :=
  { function := { f with args := [a0, a1], results := [a0], addressArgs := [a0], addressResults := [a0] }
    left := [⟨0x1000#32, assemble 0x1000 0x3000 0x3100 code⟩]
    right := [⟨0x2000#32, assemble 0x2000 0x4000 0x4100 code⟩]
    calls := [{ g with args := [a0], results := [a0], addressArgs := [a0], addressResults := [a0],
                       memory := [⟨sp, 0#32, 4, .write⟩, ⟨sp, 4#32, 4, .scratch⟩] },
      { h with mayRead := [a1], results := [a0, a1], memory := [⟨sp, 8#32, 4, .fill⟩, ⟨sp, 12#32, 4, .read⟩] }]
    variables := [{ name := "x", left := 0x9000#32, right := 0xa004#32, size := 12, addresses := [8] },
      { name := "k", left := 0x900c#32, right := 0xa010#32, size := 4, kind := .constant }] }

private def madeUpInput : StateM StdGen CallRuns.Input := do
  let value := pick [0#32, 1#32, 2#32, 0x80#32, 0xffff#32, 0x12345678#32, 0xffffffff#32]
  let salt ← value
  return {
    registers := [(ra, 0x100#32), (sp, ← pick [0x7f00#32, 0x7ef0#32]), (a0, 0x9000#32), (a1, ← value),
      (a2, ← value), (a3, ← value), (t0, ← value), (s0, ← value)]
    memory := fun place => (place ^^^ salt) * 0x9e3779b1#32 }

/-- Runs of the same code on both sides, with and without variables that moved, and how many calls the left side did -/
private def madeUpRuns (moved : Bool) (seed : Nat) : StateM StdGen (List Result × Nat) := do
  let code ← body (if moved then [0, 4, 8] else [0, 4, 8, 12])
  let c : Variables.Claim := if moved then movedClaim code else madeUpClaim code
  let input ← madeUpInput
  let answers := madeUp seed
  let both := CallRuns.runs c input answers 200
  -- what `Side.follow` gets are the states and answers of the check that proofs use
  let s : State := settle ⟨CallRuns.regsOf input.values, fun a => byteAt { first := input.memory } a⟩
  let t : State := if moved then settle (VariableCheck.acrossState c s) else s
  let left (k : Nat) (_ : Function) := VariableCheck.keepConstants c.variables s.mem (answers k)
  let right (k : Nat) (g : Function) :=
    if moved then VariableCheck.acrossAnswer c.variables (c.describe g) (left k g) else answers k
  let name := s!"made-up code {seed}{if moved then " with variables that moved" else ""}"
  return ([
    check s!"{name}: the left run is what `Side.follow` does"
      (sameRun (c.leftSide s.regs) 0x1000#32 input.stack s left both.left),
    check s!"{name}: the right run is what `Side.follow` does"
      (sameRun (c.rightSide t.regs) 0x2000#32 input.stack t right both.right),
    -- the code uses addresses as numbers, so with variables that moved it can differ
    check s!"{name}: the same code shows no difference"
      (moved || CallRuns.compare c input answers 200 == none)], both.left.calls.length)

private def madeUpCode : List Result :=
  let (cases, _) := (List.range 60).mapM (madeUpRuns false) |>.run (mkStdGen 1)
  let (moved, _) := (List.range 60).mapM (madeUpRuns true) |>.run (mkStdGen 2)
  let calls := ((cases ++ moved).map (·.2)).sum
  check s!"the made-up code has several calls: {calls} in {cases.length + moved.length} runs"
      (calls > 3 * (cases.length + moved.length)) ::
    (cases ++ moved).flatMap (·.1)

def suite : Suite where
  name := "runs with calls"
  run _ := return .all (said ++ kept' ++ [1, 2, 3].flatMap answers ++ madeUpCode)

end Tests.CallRuns
