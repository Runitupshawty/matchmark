/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallDifferent
import Tests.Code
import Tests.Samples
import Tests.Variables

/-!
The search for differences in code whose variables moved: what it finds for each pair of the answers in
`docs/design/moved-variables.md`, that what the trial runs call a difference is one for the check of the proof, what
the answer says, and that Lean accepts the proofs that the search writes.
-/

set_option autoImplicit false

namespace Tests.VariableDifferent

open Matchmark RV32 Matchmark.Prove CallDifferent Tests.Code Tests.Variables
open Tests.Samples (ret)
open System (FilePath)

/-! ## More pairs -/

/-- The instructions at 0x1000 on the left and at 0x2000 on the right, with calls of the named functions -/
def calling (f : Variables.Function) (left right : List Word) (calls : List Variables.Function)
    (variables : List Variables.Variable) : Variables.Claim :=
  { Tests.Variables.claim f left right variables with calls }

/-- `p`, which holds an address -/
def pointer : Variables.Variable := { p with addresses := [0] }

/-- `p = &x;` where the claim says that `p` holds an address -/
def storedPointer : Variables.Claim := { stored with variables := [x, pointer] }

/-- `return &x == 0;` -/
def comparedWithZero : Variables.Claim :=
  claim fNumber [lui a0 0x9000#32, sltiu a0 a0 1, ret] [lui a0 0xa000#32, sltiu a0 a0 1, ret] [x]

/-- `return q == &x;` for an address `q` -/
def comparedWithAddress : Variables.Claim :=
  claim fRead [lui a5 0x9000#32, sub a0 a0 a5, sltiu a0 a0 1, ret] [lui a5 0xa000#32, sub a0 a0 a5, sltiu a0 a0 1, ret]
    [x]

/-- `return (unsigned) &x >> 4;` -/
def shifted : Variables.Claim :=
  claim fNumber [lui a0 0x9000#32, srli a0 a0 4, ret] [lui a0 0xa000#32, srli a0 a0 4, ret] [x]

/-- `return p;` for the variable `p`, which held an address at the start -/
def pointerRead (f : Variables.Function) : Variables.Claim :=
  claim f [lui a5 0xb000#32, lw a0 0 a5, ret] [lui a5 0xc000#32, lw a0 0 a5, ret] [x, pointer]

/--
`return *p;` for the variable `p`, which held an address at the start. It can be the address of `p` itself, and then
the result is an address as a number.
-/
def pointerFollowed : Variables.Claim :=
  claim fNumber [lui a5 0xb000#32, lw a5 0 a5, lw a0 0 a5, ret] [lui a5 0xc000#32, lw a5 0 a5, lw a0 0 a5, ret]
    [x, pointer]

/-- `*q = &x;` for a buffer `q` of the caller -/
def storedInBuffer : Variables.Claim :=
  claim { f with args := [a0], memory := [⟨a0, 0#32, 4, .write⟩] }
    [lui a5 0x9000#32, sw a5 0 a0, ret] [lui a5 0xa000#32, sw a5 0 a0, ret] [x]

/-- `return x;` where `gp` holds the address of `x` -/
def throughGp : Variables.Claim :=
  { claim fNumber [lw a0 0 3, ret] [lw a0 0 3, ret] [x] with gp := some (0x9000#32, 0xa000#32) }

/-- `gp` returned as a number -/
def gpReturned : Variables.Claim :=
  { claim fNumber [addi a0 3 0, ret] [addi a0 3 0, ret] [x] with gp := some (0x9000#32, 0xa000#32) }

/-- `return h;` for a function `h` -/
def functionAddress (f : Variables.Function) : Variables.Claim :=
  claim f [lui a0 0x5000#32, ret] [lui a0 0x6000#32, ret]
    [{ name := "h", left := 0x5000#32, right := 0x6000#32, size := 4, kind := .code }]

/-- A named function without arguments, at 0x3000 on the left and at 0x4000 on the right -/
def g : Variables.Function :=
  { name := "g", left := 0x3000#32, right := 0x4000#32, args := [], results := [], stack := 0 }

private def fCalls : Variables.Function := { fNumber with stack := 16 }

/-- `g(); return x;` and `int y = x; g(); return y;` -/
def loadMoved (kind : Variables.Kind) : Variables.Claim :=
  calling fCalls
    [addi sp sp (-16), sw ra 12 sp, call 0x1000 2 0x3000, lui a5 0x9000#32, lw a0 0 a5, lw ra 12 sp, addi sp sp 16, ret]
    [addi sp sp (-16), sw ra 12 sp, sw s0 8 sp, lui a5 0xa000#32, lw s0 0 a5, call 0x2000 5 0x4000, addi a0 s0 0,
      lw s0 8 sp, lw ra 12 sp, addi sp sp 16, ret]
    [g] [{ x with kind }]

/-- `g(a);` for the number or address `a` that `load` puts into `a0` -/
def passes (g : Variables.Function) (load : Word → List Word) : Variables.Claim :=
  let code (first gAt x : Nat) :=
    let before := [addi sp sp (-16), sw ra 12 sp] ++ load (.ofNat 32 x)
    before ++ [call first before.length gAt, lw ra 12 sp, addi sp sp 16, ret]
  calling { f with stack := 16 } (code 0x1000 0x3000 0x9000) (code 0x2000 0x4000 0xa000) [g] [x]

private def gNumber : Variables.Function := { g with args := [a0] }

private def gAddress : Variables.Function := { g with args := [a0], addressArgs := [a0] }

/-- `x = 1; g(&x); x = 3;` and `x = 2; g(&x); x = 3;` for a `g` with this memory -/
def otherAtCall (memory : List Calls.Memory) : Variables.Claim :=
  let g := { g with memory }
  let code (first gAt : Nat) (x : Word) (n : Int) := [addi sp sp (-16), sw ra 12 sp, lui a0 x, addi a4 zero n,
    sw a4 0 a0, call first 5 gAt, lui a5 x, addi a4 zero 3, sw a4 0 a5, lw ra 12 sp, addi sp sp 16, ret]
  calling { f with stack := 16 } (code 0x1000 0x3000 0x9000#32 1) (code 0x2000 0x4000 0xa000#32 2) [g] [x]

/-- `g` reads the four bytes at `a0`. -/
def gReads : List Calls.Memory := [⟨a0, 0#32, 4, .read⟩]

/-- `return g();` where `g` returns an address -/
def returnsAnswer (f : Variables.Function) : Variables.Claim :=
  let code (first gAt : Nat) := [addi sp sp (-16), sw ra 12 sp, call first 2 gAt, lw ra 12 sp, addi sp sp 16, ret]
  calling { f with stack := 16 } (code 0x1000 0x3000) (code 0x2000 0x4000)
    [{ g with results := [a0], addressResults := [a0] }] [x]

/-- A variable of 4 KB -/
def large (kind : Variables.Kind) : Variables.Variable :=
  { name := "t", left := 0x100000#32, right := 0x200000#32, size := 0x1000, kind }

/-- `g(); return t[last];` on the left and `g(); return t[last] + n;` on the right, for a large table `t` of constants -/
def largeTable (n : Int) : Variables.Claim :=
  let code (first gAt : Nat) (behind : Word) (n : Int) := [addi sp sp (-16), sw ra 12 sp, call first 2 gAt,
    lui a5 behind, lw a0 (-4) a5, addi a0 a0 n, lw ra 12 sp, addi sp sp 16, ret]
  calling fCalls (code 0x1000 0x3000 0x101000#32 0) (code 0x2000 0x4000 0x201000#32 n) [g] [large .constant]

/-- `t[last] = 1;` on the left and `t[last] = n;` on the right, for a large array `t` -/
def largeArray (n : Int) : Variables.Claim :=
  let code (behind : Word) (n : Int) := [lui a5 behind, addi a4 zero n, sw a4 (-4) a5, ret]
  claim f (code 0x101000#32 1) (code 0x201000#32 n) [large .data]

/-! ## What the search finds -/

/-- What the trial runs find: nothing, a difference that perhaps does not count, or one that counts -/
inductive Finds where
  | nothing
  | perhaps
  | different
  deriving BEq, Repr

def table : List (String × Variables.Claim × Finds) := [
  ("a counter that moved", counter, .nothing),
  ("two variables that changed places", swapped, .nothing),
  ("the same code for two variables that changed places", sameCode, .different),
  ("a loop over an array that moved", loop, .nothing),
  ("an address returned as an address", address fAddress, .nothing),
  ("an address returned as a number", address fNumber, .different),
  ("a number in and an address out", address fGet, .nothing),
  ("NULL as an address", null, .nothing),
  ("an address in the own stack", frame, .perhaps),
  ("a read through a pointer", readThrough, .nothing),
  ("the address behind the end", pastEnd, .perhaps),
  ("the byte behind the end", behind, .different),
  ("the distance of two addresses", distance, .different),
  ("an address stored where the claim says nothing about it", stored, .different),
  ("an address stored into a word that holds one", storedPointer, .nothing),
  ("an address stored into a buffer of the caller", storedInBuffer, .perhaps),
  ("an address compared with zero", comparedWithZero, .nothing),
  ("an address compared with another one", comparedWithAddress, .nothing),
  ("an address through a shift", shifted, .different),
  ("an address that was in memory, returned as one", pointerRead fAddress, .nothing),
  ("an address that was in memory, returned as a number", pointerRead fNumber, .different),
  ("a read through an address that was in memory", pointerFollowed, .different),
  ("a variable found through gp", throughGp, .nothing),
  ("gp returned as a number", gpReturned, .different),
  ("the address of a function returned as an address", functionAddress fAddress, .nothing),
  ("the address of a function returned as a number", functionAddress fNumber, .different),
  ("a constant read before and after a call", loadMoved .constant, .nothing),
  ("a variable read before and after a call", loadMoved .data, .different),
  ("an address as an argument that is one", passes gAddress fun x => [lui a0 x], .nothing),
  ("an address as an argument that is a number", passes gNumber fun x => [lui a0 x], .different),
  ("the address behind the end as an argument", passes gAddress fun x => [lui a0 x, addi a0 a0 4], .perhaps),
  ("a variable that differs at a call and that the called function reads", otherAtCall gReads, .different),
  ("a variable that differs at a call", otherAtCall [], .perhaps),
  ("an address that a call returns, returned as one", returnsAnswer fAddress, .nothing),
  ("an address that a call returns, returned as a number", returnsAnswer fNumber, .different),
  ("a large table of constants, read after a call", largeTable 0, .nothing),
  ("a large table of constants, with another result", largeTable 1, .different),
  ("the last word of a large array", largeArray 1, .nothing),
  ("another number in the last word of a large array", largeArray 2, .different)]

/-- What the search finds. For a difference that counts, the check holds for the example and for its simplest form. -/
def finds (c : Variables.Claim) : IO Finds := do
  let found ← find c 5000 (trials := 200)
  match found.shown with
  | some e => return if e.holds c && (← simplify c e 2000).holds c then .different else .nothing
  | none => return if found.perhaps.isSome then .perhaps else .nothing

/--
Whether the trial runs and the check of the proof agree for many inputs, and most inputs are ones that the claim says
something about
-/
def agrees (c : Variables.Claim) : Bool :=
  let pool := numbers c
  let examples := ((List.range 60).map (Example.ofSeed c pool)).filter (·.ready c)
  examples.length > 45 && examples.all fun e => ((CallRuns.compare c e.input e.answer).any (·.counts)) == e.holds c

/-! ## What the answer says -/

/-- The text for the first difference that perhaps does not count -/
def perhapsSaid (c : Variables.Claim) : IO String := do
  let some (e, d) := (← find c 5000 (trials := 200)).perhaps | return "no difference"
  return perhapsText c e d

/-- The lines for the simplest example that the search finds -/
def lines (c : Variables.Claim) : IO String := do
  let some e := (← find c 5000).shown | return "no difference"
  return "\n".intercalate ((← simplify c e 5000).lines c)

def said : List (String × IO String × List String) := [
  ("the same code for two variables that changed places", lines sameCode,
    ["the byte at 0x0000a00", " on the left and 0x0000900", "At the end, the byte at 0x0000900"]),
  ("an address that was in memory", lines (pointerRead fNumber),
    ["At the end, a0 is 0x00009000 on the left and 0x0000a000 on the right."]),
  ("an address that a call returns", lines (returnsAnswer fNumber),
    ["Call 1, of g, answers a0 = 0x0000900", " on the left and 0x0000a00"]),
  ("gp returned as a number", lines gpReturned, ["gp = 0x00009000 on the left and 0x0000a000 on the right"]),
  ("the address behind the end", perhapsSaid pastEnd,
    ["a0 is 0x00009004 on the left and 0x0000a004 on the right.", "just behind the end of a variable"]),
  ("the address behind the end as an argument", perhapsSaid (passes gAddress fun x => [lui a0 x, addi a0 a0 4]),
    ["At call 1, a0 is 0x00009004", "just behind the end of a variable"]),
  ("an address in a buffer", perhapsSaid storedInBuffer, ["a claim can name such a word only in a variable"]),
  ("an address in the own stack", perhapsSaid frame, ["a0 holds an address in the stack"])]

/-! ## The proofs -/

/-- The start of a file with a proof about claims of this repository -/
private def header : String :=
  "import Matchmark.Prove.VariableCheck\nimport Tests.VariableDifferent\n\n" ++
    "open Tests.Variables Tests.VariableDifferent\n\n"

/-- Whether Lean accepts the proof that the search writes for a claim, which is `source` in this file -/
def accepted (dir : FilePath) (name source : String) (c : Variables.Claim) : IO Result := do
  let some e := (← find c 5000).shown | return check s!"{name}: a difference is found" false
  let e ← simplify c e 2000
  let file := dir / s!"{name}.lean"
  IO.FS.writeFile file <| header ++
    s!"theorem verdict : ({source} : Matchmark.Variables.Claim).Different := by\n{e.proof c}\n"
  let answer ← IO.Process.output {
    cmd := "lean", args := #[file.toString], env := #[("LEAN_PATH", some ".lake/build/lib/lean")] }
  return check s!"{name}: Lean accepts the proof\n{answer.stdout}{answer.stderr}" (answer.exitCode == 0)

/-- The proof for one claim does not prove another one. -/
def refused (dir : FilePath) : IO Result := do
  let some e := (← find sameCode 5000).shown | return check "a difference is found" false
  let file := dir / "refused.lean"
  IO.FS.writeFile file <| header ++
    s!"theorem verdict : swapped.Different := by\n{e.proof sameCode}\n"
  let answer ← IO.Process.output {
    cmd := "lean", args := #[file.toString], env := #[("LEAN_PATH", some ".lake/build/lib/lean")] }
  return check s!"the proof for other code is refused\n{answer.stdout}" <|
    answer.exitCode != 0 && answer.stdout.contains "decide"

def suite : Suite where
  name := "find differences in moved variables"
  run _ := IO.FS.withTempDir fun dir => Samples.sideBySide <|
    (table.map fun (label, c, expected) => do
      let found ← finds c
      return check s!"{label}: the search finds {repr found} and not {repr expected}" (found == expected)) ++
    (table.map fun (label, c, _) =>
      return check s!"{label}: the trial runs and the check of the proof agree" (agrees c)) ++
    (said.map fun (label, text, parts) => do
      let text ← text
      return check s!"{label}: the answer says why\n{text}" (parts.all (text.contains ·))) ++
    [accepted dir "same-code" "sameCode" sameCode,
      accepted dir "stored" "stored" stored,
      accepted dir "gp" "gpReturned" gpReturned,
      accepted dir "at-a-call" "otherAtCall gReads" (otherAtCall gReads),
      accepted dir "large-table" "largeTable 1" (largeTable 1),
      accepted dir "large-array" "largeArray 2" (largeArray 2),
      refused dir]

end Tests.VariableDifferent
