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

/-- Whether the search finds an example for which the check of the proof holds -/
def found (c : Calls.Claim) : IO Bool := do
  let result ← find c 5000
  return result.shown.any fun e => e.holds c && (simplify c e).holds c

/-- Whether no trial run of the search differs, not even in a way that perhaps does not count -/
def quiet (c : Calls.Claim) : IO Bool := do
  let result ← find c 3000 (trials := 300)
  return result.shown.isNone && result.perhaps.isNone

/-- Whether a difference that perhaps does not count keeps only the numbers that it needs, from a dense example -/
def perhapsSimplified : Bool :=
  let e := Example.ofSeed perhapsRead (numbers perhapsRead) 1
  match CallRuns.compare perhapsRead e.input e.answer with
  | some d =>
    let (simple, _) := simplifyPerhaps perhapsRead e d
    e.registers.length > 2 && simple.registers.map (·.1) == [1#5, 2#5] && simple.bytes.isEmpty &&
      simple.replies.all fun r => r.registers.isEmpty && r.bytes.isEmpty && r.parts.isEmpty
  | none => false

/-- The answers of `compare` for claim files with calls -/
def compared (dir : FilePath) : IO Result := do
  let file (name : String) (c : Calls.Claim) : IO String := do
    IO.FS.writeFile (dir / name) (ClaimFile.renderAny (.calls c))
    return (dir / name).toString
  let respond (args : List String) := Cli.respond args (say := fun _ => pure ())
  let leftOutFile ← file "left-out.json" leftOut
  let twiceFile ← file "twice.json" twice
  let perhapsFile ← file "perhaps.json" perhapsRead
  return .all [
    Tests.Cli.expect "a difference in a register that the function perhaps reads" (← respond ["compare", perhapsFile])
      "unknown" 2 "At call 1, a1 is 0x00000001 on the left and 0x00000002 on the right.",
    Tests.Cli.expect "a call that is left out" (← respond ["compare", leftOutFile]) "different" 1
      "At call 1 the left side calls g and the right side returns.",
    Tests.Cli.expect "the same calls" (← respond ["compare", twiceFile]) "unknown" 2 "both sides did the same"]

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
      ("a register that may differ at the end", otherScratchRegister)].mapM fun (label, c) => do
        return check s!"{label}: no trial run differs" (← quiet c)
    let simple := check "a difference that perhaps does not count is shown with few numbers" perhapsSimplified
    return .all (pairs ++ alike ++ same ++ [simple, ← compared dir])

end Tests.CallDifferent
