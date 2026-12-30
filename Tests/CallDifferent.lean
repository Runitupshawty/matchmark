/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Matchmark.Prove.CallDifferent
import Tests.CallPairs
import Tests.Cli

/-!
The search for differences in code with calls: which pairs it finds a difference for, what the answer shows, and
that `compare` answers `different` only with a proof that the judge accepts.
-/

namespace Tests.CallDifferent

open Matchmark Matchmark.Prove CallDifferent Tests.Calls
open System (FilePath)

/-- A call that is left out: `g();` and nothing -/
def leftOut : Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32] [0x00008067#32] [g]

def gVariable : Calls.Function := { g with memory := [⟨10#5, 0#32, 4, .write⟩] }

def gArgument : Calls.Function := { g with memory := [⟨2#5, 0#32, 4, .scratch⟩] }

/-- `int x = 5; g(&x);` and `int x = 7; g(&x);` -/
def otherVariable : Calls.Claim := claim f
  [0xfe010113#32, 0x00112e23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x7ed010ef#32, 0x01c12083#32,
    0x02010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00700793#32, 0x00f12623#32, 0x00c10513#32, 0x7ed010ef#32, 0x01c12083#32,
    0x02010113#32, 0x00008067#32]
  [gVariable]

/-- `g(…, 5);` and `g(…, 7);`, with the number on the stack -/
def otherArgument : Calls.Claim := claim f
  [0xfe010113#32, 0x00112e23#32, 0x00500793#32, 0x00f12023#32, 0x7f1010ef#32, 0x01c12083#32, 0x02010113#32,
    0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00700793#32, 0x00f12023#32, 0x7f1010ef#32, 0x01c12083#32, 0x02010113#32,
    0x00008067#32]
  [gArgument]

/-- `int x = 5; g(&x); return x;` and `int x = 5; int y = x; g(&x); return y;` -/
def movedLoad : Calls.Claim := claim { f with results := [10#5] }
  [0xfe010113#32, 0x00112e23#32, 0x00812c23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x7e9010ef#32,
    0x00c12403#32, 0x00040513#32, 0x01c12083#32, 0x01812403#32, 0x02010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00812c23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x00c12403#32,
    0x7e5010ef#32, 0x00040513#32, 0x01c12083#32, 0x01812403#32, 0x02010113#32, 0x00008067#32]
  [gVariable]

/-- A number stays in the stack frame during `g();` on the left, and below the stack pointer on the right. -/
def belowTheStack : Calls.Claim := claim { f with args := [11#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00b12423#32, 0xfeb12e23#32, 0x7f1010ef#32, 0x00812503#32, 0x00c12083#32,
    0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00b12423#32, 0xfeb12e23#32, 0x7f1010ef#32, 0xffc12503#32, 0x00c12083#32,
    0x01010113#32, 0x00008067#32]
  [g]

/-- `return g(1);` with the code of `g` in the claim, which adds 1 on the left and 2 on the right -/
def withCode : Calls.Claim :=
  let code := [0xff010113#32, 0x00112623#32, 0x00100513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  ⟨{ f with results := [10#5] },
    [⟨0x1000#32, code.map .word⟩, ⟨0x3000#32, [.word 0x00150513#32, .word 0x00008067#32]⟩],
    [⟨0x2000#32, code.map .word⟩, ⟨0x4000#32, [.word 0x00250513#32, .word 0x00008067#32]⟩], []⟩

/-- The same code on both sides, with a stack pointer at the call that is no multiple of 16 -/
def unaligned : Calls.Claim :=
  let code := [0xff810113#32, 0x00112223#32, 0x7f9010ef#32, 0x00412083#32, 0x00810113#32, 0x00008067#32]
  claim f code code [g]

/-- The pairs of the table in `docs/design/calls.md`, and whether each is `different` -/
def table : List (String × Calls.Claim × Bool) := [
  ("return g(2 * x) + 1 with a shift and with an addition", twice, false),
  ("g(); h(); and h(); g();", otherOrder, true),
  ("g(); and nothing", leftOut, true),
  ("int x = 5; g(&x); and int x = 7; g(&x);", otherVariable, true),
  ("g(…, 5); and g(…, 7); on the stack", otherArgument, true),
  ("a load before and after g(&x)", movedLoad, true),
  ("a number in the stack frame and below the stack pointer", belowTheStack, true),
  ("g adds 1 and g adds 2", withCode, true),
  ("a stack pointer that is no multiple of 16 at the call", unaligned, false)]

/-! ## Pairs that look different and are not -/

/-- `t0 = 1; g(); return t0;` and the same with `t0 = 2`: `g` may change `t0`, and gives both sides the same. -/
def changedByCall : Calls.Claim := claim { f with results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00100293#32, 0x7f5010ef#32, 0x00028513#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00200293#32, 0x7f5010ef#32, 0x00028513#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  [g]

/--
`f` gets an argument on the stack that only a `scratch` part has. Each side writes another number there with
`li t0, 1; sw t0, 0(sp)`, and then calls `g`.
-/
def scratchByte : Calls.Claim := claim { f with memory := [⟨2#5, 0#32, 4, .scratch⟩] }
  [0x00100293#32, 0x00512023#32, 0xff010113#32, 0x00112623#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  [0x00200293#32, 0x00512023#32, 0xff010113#32, 0x00112623#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  [g]

/-- `g(1)` and `g(2)` with the number in `a1`, which `g` perhaps reads: the difference perhaps does not count. -/
def perhapsRead : Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x00100593#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00200593#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [{ g with mayRead := [11#5] }]

/-- `f` keeps its argument in `s0` during `g();` on the left, and in its stack frame on the right, and returns it. -/
def keptAcrossCall : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00812423#32, 0x00050413#32, 0x7f1010ef#32, 0x00040513#32, 0x00c12083#32,
    0x00812403#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00a12423#32, 0x7f5010ef#32, 0x00812503#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  [g]

/-- `t0 = 1; return;` and `t0 = 2; return;`: `t0` may differ at the end. -/
def otherScratchRegister : Calls.Claim := claim { f with results := [10#5] }
  [0x00100293#32, 0x00008067#32] [0x00200293#32, 0x00008067#32] [g]

/-- `g(1)` and `g(2)` with the number in `a0`, and `g` only for `a0 = 7`: the description does not cover the calls. -/
def assumeBroken : Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x00100513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00200513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [{ g with args := [10#5], assume := [.eq 10#5 7#32] }]

/--
`g((x << 25) >> 25)` with a signed shift, and `g(x)`, for an `x` in `a0` that meets these conditions. The two calls
are alike from -64 to 63.
-/
def sevenBits (assume : List Cond) : Calls.Claim := claim { f with args := [10#5], assume }
  [0xff010113#32, 0x00112623#32, 0x01951513#32, 0x41955513#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [{ g with args := [10#5] }]

/-- `g(*p)` and `g(*q)`, for a word at `p` that is a multiple of four, and one at `q` that shares no byte with it -/
def twoWords : Calls.Claim :=
  let p : Calls.Memory := ⟨10#5, 0#32, 4, .read⟩
  let q : Calls.Memory := ⟨11#5, 0#32, 4, .read⟩
  claim { f with
      args := [10#5, 11#5], memory := [p, q]
      assume := [.multipleOf 10#5 4, .multipleOf 11#5 4, .apart ⟨10#5, 0#32, 4, .read⟩ ⟨11#5, 0#32, 4, .read⟩] }
    [0xff010113#32, 0x00112623#32, 0x00052503#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
    [0xff010113#32, 0x00112623#32, 0x0005a503#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
    [{ g with args := [10#5] }]

/-- Whether each example that meets the conditions does so with other numbers than zeros, for most of the examples -/
def conditionsMet (c : Calls.Claim) : Bool :=
  let examples := (List.range 200).map (Example.ofSeed c (numbers c))
  let ready := examples.filter (·.ready c)
  ready.length > 150 && (ready.map fun e => e.state.regs 10#5).eraseDups.length > 3

/-- `g(1)` and `g(2)` with the number in `a0`, and a stack frame of 8 bytes: `sp` is no multiple of 16 at the call. -/
def unalignedArgument : Calls.Claim := claim f
  [0xff810113#32, 0x00112223#32, 0x00100513#32, 0x7f5010ef#32, 0x00412083#32, 0x00810113#32, 0x00008067#32]
  [0xff810113#32, 0x00112223#32, 0x00200513#32, 0x7f5010ef#32, 0x00412083#32, 0x00810113#32, 0x00008067#32]
  [{ g with args := [10#5] }]

/-- `char b[4]; g(b); return b[1];` on both sides. `g` fills the four bytes. -/
def bufferCode : List RV32.Word :=
  [0xfe010113#32, 0x00112e23#32, 0x00810513#32, 0x7f5010ef#32, 0x00914503#32, 0x01c12083#32, 0x02010113#32,
    0x00008067#32]

def gFills : Calls.Function := { g with memory := [⟨10#5, 0#32, 4, .fill⟩] }

/-- The same, with the address of the buffer among the arguments of `g` -/
def addressArgument : Calls.Claim := claim { f with results := [10#5] } bufferCode bufferCode
  [{ gFills with args := [10#5] }]

/-- The same, with the address of the buffer only in the memory of `g` -/
def addressInMemory : Calls.Claim := claim { f with results := [10#5] } bufferCode bufferCode [gFills]

/-- `return sp;` on both sides -/
def addressReturned : Calls.Claim := claim { f with results := [10#5] } [0x00010513#32, 0x00008067#32]
  [0x00010513#32, 0x00008067#32] [g]

/--
`return g() == 0x12345678;` with the number from `lui` and `addi`, and `g(); return 0;`. Only one answer of `g`
shows a difference.
-/
def constantOfTwo : Calls.Claim := claim { f with results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x123452b7#32, 0x67828293#32, 0x00000593#32, 0x00551463#32,
    0x00100593#32, 0x00058513#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00000513#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [{ g with results := [10#5] }]

/-- The claim with `Tests.Cli.oddName` for each called function -/
def oddlyNamed (c : Calls.Claim) : Calls.Claim :=
  { c with calls := c.calls.map ({ · with name := Tests.Cli.oddName }) }

/-- Whether the lines of the simplest example that the search finds hold no odd character of the name -/
def plainLines (c : Calls.Claim) : IO (Bool × List String) := do
  let some e := (← find c 5000).shown | return (false, [])
  let lines := (← simplify c e 60000).lines c
  let plain := lines.all fun line => !line.any fun ch => ch == '\n' || ch == '\r' || ch == '\x1b' || ch == '\u202e'
  return (plain && lines.any (·.contains "g?equivalent"), lines)

/-- Whether the search finds an example for which the check of the proof holds -/
def found (c : Calls.Claim) : IO Bool := do
  let result ← find c 5000
  let some e := result.shown | return false
  return e.holds c && (← simplify c e 60000).holds c

/-- Whether no trial run of the search differs, not even in a way that perhaps does not count -/
def quiet (c : Calls.Claim) : IO Bool := do
  let result ← find c 3000 (trials := 300)
  return result.shown.isNone && result.perhaps.isNone

/-- Whether a difference that perhaps does not count keeps only the numbers that it needs, from a dense example -/
def perhapsSimplified : IO Bool := do
  let e := Example.ofSeed perhapsRead (numbers perhapsRead) 1
  match CallRuns.compare perhapsRead e.input e.answer with
  | some d =>
    let (simple, _) ← simplifyPerhaps perhapsRead e d 60000
    return e.registers.length > 2 && simple.registers.map (·.1) == [1#5, 2#5] && simple.bytes.isEmpty &&
      simple.replies.all fun r => r.registers.isEmpty && r.bytes.isEmpty && r.parts.isEmpty
  | none => return false

/--
`g(a ^ b);` and `g(a | b);` behind a loop of 2000 rounds that stores a word and loads another one, so each run of the
check takes long.
-/
def behindALongLoop : Calls.Claim :=
  let code (operation : RV32.Word) := [0xff010113#32, 0x00112623#32, 0x7d000293#32, 0x00512423#32, 0x00c12303#32,
    0xfff28293#32, 0xfe029ae3#32, operation, 0x7e1010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  claim { f with args := [10#5, 11#5] } (code 0x00b54533#32) (code 0x00b56533#32) [{ g with args := [10#5] }]

/--
Whether an example with long runs still shows the difference if there is no time to take out all numbers. Only `ra`,
`sp`, `a0` and `a1` are needed.
-/
def simplifiedInTime : IO Result := do
  let some e := (← find behindALongLoop 60000).shown | return check "long runs: a difference is found" false
  let start ← IO.monoMsNow
  let simple ← simplify behindALongLoop e 300
  let took := (← IO.monoMsNow) - start
  return check s!"long runs: {simple.registers.length} of {e.registers.length} registers are left after {took} ms" <|
    simple.holds behindALongLoop && simple.registers.length > 4

/-- The answers of `compare` for claim files with calls -/
def compared (dir : FilePath) : IO Result := do
  let file (name : String) (c : Calls.Claim) : IO String := do
    IO.FS.writeFile (dir / name) (ClaimFile.renderAny (.calls c))
    return (dir / name).toString
  let respond (args : List String) := Cli.respond args (say := fun _ => pure ())
  let leftOutFile ← file "left-out.json" leftOut
  let twiceFile ← file "twice.json" twice
  let perhapsFile ← file "perhaps.json" perhapsRead
  let unknownWith (label : String) (c : Calls.Claim) (mentions : String) : IO Result := do
    return Tests.Cli.expect label (← respond ["compare", ← file s!"{label}.json" c]) "unknown" 2 mentions
  -- a proof about calls is not kept, because the next run could not show its example
  let answers := dir / "answers"
  let keptTwice ← [1, 2].mapM fun n => do
    let answer ← Cli.respond ["compare", leftOutFile] (answers := some answers) (say := fun _ => pure ())
    return Tests.Cli.expect s!"a call that is left out, with kept proofs, run {n}" answer "different" 1
      "At call 1 the left side calls g and the right side returns."
  let kept ← if ← answers.pathExists then
      pure ((← answers.readDir).toList.map (·.fileName) |>.filter (· ≠ "lock")) else pure []
  let odd ← [("a register that the called function perhaps reads", perhapsRead),
    ("an address in the stack among the arguments", addressArgument)].mapM fun (label, c) => do
      let answer ← respond ["compare", ← file s!"odd-{label}.json" (oddlyNamed c)]
      return check s!"{label}, with an odd name: the reason holds the name only printable\n{answer.1}" <|
        answer.2 == 2 && Tests.Cli.clean answer.1 && answer.1.contains "g?equivalent"
  return .all ([
    Tests.Cli.expect "a difference in a register that the function perhaps reads" (← respond ["compare", perhapsFile])
      "unknown" 2 "At call 1, a1 is 0x00000001 on the left and 0x00000002 on the right.",
    Tests.Cli.expect "a call that is left out" (← respond ["compare", leftOutFile]) "different" 1
      "At call 1 the left side calls g and the right side returns.",
    Tests.Cli.expect "the same calls" (← respond ["compare", twiceFile]) "equivalent" 0 "Proof accepted by",
    ← unknownWith "a condition of the description that does not hold" assumeBroken
      ("At call 1 on the left side, the description of g does not cover the call: the condition a0 = 0x00000007 " ++
        "does not hold, as a0 is 0x00000001."),
    ← unknownWith "a stack pointer that is no multiple of 16 at the call" unalignedArgument
      "the description of g does not cover the call: sp is 0x00007ef8, which is not a multiple of 16.",
    ← unknownWith "an address in the stack among the arguments" addressArgument
      ("a0 holds an address in the stack, which is another number when the two stacks are at different places, " ++
        "so it cannot be in `arguments` of g"),
    ← unknownWith "an address in the stack among the arguments: the two numbers" addressArgument
      "a0 is 0x00007ee8 on the left and 0x40007ee8 on the right.",
    ← unknownWith "an address in the stack that is returned" addressReturned
      ("a0 holds an address in the stack, which is another number when the two stacks are at different places. " ++
        "Code that shows such an address is not equivalent"),
    Tests.Cli.expect "a constant of lui and addi" (← respond ["compare", ← file "constant.json" constantOfTwo])
      "different" 1 "Call 1, of g, answers a0 = 0x12345678.",
    Tests.Cli.expect "a condition on the argument that hides the difference"
      (← respond ["compare", ← file "below.json" (sevenBits [.below 10#5 64#32])]) "equivalent" 0,
    ← unknownWith "conditions on the argument that no number meets"
      (sevenBits [.eq 10#5 64#32, .below 10#5 64#32])
      "no input meets the conditions a0 = 0x00000040 and a0 below 0x00000040 (unsigned)",
    check s!"a proof about calls is not kept: {kept}" kept.isEmpty] ++ keptTwice ++ odd)

def suite : Suite where
  name := "find call differences"
  run _ := IO.FS.withTempDir fun dir => do
    let finds (label : String) (c : Calls.Claim) (expected : Bool) : IO Result := do
      let ok := (← found c) == expected
      return check s!"{label}: the search {if expected then "finds no" else "finds a"} difference" ok
    let pairs ← table.mapM fun (label, c, expected) => finds label c expected
    let alike ← [("a register that the called function may change", changedByCall),
      ("a byte that only a scratch part has", scratchByte),
      ("a register that the called function perhaps reads", perhapsRead),
      ("a number in a protected register and in the stack frame", keptAcrossCall),
      ("a register that may differ at the end", otherScratchRegister)].mapM fun (label, c) => finds label c false
    let same ← [("the same calls", twice), ("a register that the called function may change", changedByCall),
      ("a byte that only a scratch part has", scratchByte),
      ("a number in a protected register and in the stack frame", keptAcrossCall),
      ("a register that may differ at the end", otherScratchRegister),
      ("an address in the stack only in the memory of g", addressInMemory)].mapM fun (label, c) => do
        return check s!"{label}: no trial run differs" (← quiet c)
    let met ← [("numbers below 65", [Cond.below 10#5 65#32], true), ("numbers below 64", [.below 10#5 64#32], false),
      ("signed bytes", [.signed 10#5 8], true),
      ("signed bytes that are multiples of 128", [.multipleOf 10#5 128, .signed 10#5 8], true),
      ("one number", [.eq 10#5 100#32], true)].mapM fun (label, assume, expected) =>
        finds s!"an argument with 7 bits, {label}" (sevenBits assume) expected
    let words ← finds "two words that are apart" twoWords true
    let conditions := [("a signed byte", sevenBits [.signed 10#5 8]),
      ("a number below 100", sevenBits [.below 10#5 100#32]),
      ("two words that are apart", twoWords)].map fun (label, c) =>
        check s!"{label}: most examples meet the conditions" (conditionsMet c)
    let constant ← finds "a constant of lui and addi" constantOfTwo true
    let named ← [("a call that is left out", leftOut), ("a constant of lui and addi", constantOfTwo)].mapM
      fun (label, c) => do
        let (ok, lines) ← plainLines (oddlyNamed c)
        return check s!"{label}, with an odd name: the example lines hold the name only printable\n{lines}" ok
    let simple := check "a difference that perhaps does not count is shown with few numbers" (← perhapsSimplified)
    return .all (pairs ++ alike ++ same ++ named ++ met ++ conditions ++
      [words, constant, simple, ← simplifiedInTime, ← compared dir])

end Tests.CallDifferent
