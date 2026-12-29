/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Calls
import Matchmark.Trusted.ArmClaim

/-!
# Writing the statement down

Turns a claim into the Lean source of the statement that has to be proved. Lean's judge
(`lake comparator`) compares a proposed proof against exactly this text, so a proof of anything
else is refused.
-/

set_option autoImplicit false

namespace Matchmark

open RV32

/-- The two verdicts that need a proof. -/
inductive Verdict
  | equivalent
  | different
  deriving DecidableEq, Repr

namespace Challenge

/-- `0x00b50533#32` -/
def word (w : Word) : String := s!"0x{w.toHex}#32"

/-- An instruction of the code: `0x00b50533#32`, or `0x8082#16` for a 16-bit one. -/
def encoded (i : Encoded) : String := s!"0x{i.toHex}#{8 * i.size}"

/-- `10#5` -/
def reg (r : Reg) : String := s!"{r.toNat}#5"

def list {α : Type} (item : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map item) ++ "]"

/-- `.read` -/
def access : Access → String
  | .read => ".read" | .write => ".write" | .scratch => ".scratch"

/-- `⟨2#5, 0xffffffe0#32, 32, .scratch⟩` -/
def part (p : Part) : String :=
  s!"⟨{reg p.reg}, {word p.offset}, {p.size}, {access p.access}⟩"

/-- `⟨10#5, 0x00000000#32, [0x20#8, 0x83#8]⟩` -/
def known (k : Known) : String :=
  s!"⟨{reg k.reg}, {word k.offset}, {list (fun b => s!"0x{b.toHex}#8") k.bytes}⟩"

def cond : Cond → String
  | .eq r v => s!".eq {reg r} {word v}"
  | .below r v => s!".below {reg r} {word v}"
  | .multipleOf r n => s!".multipleOf {reg r} {n}"
  | .signed r n => s!".signed {reg r} {n}"
  | .apart a b => s!".apart {part a} {part b}"

/-- The start of the statement file: the imports and the claim itself. -/
def header (c : Claim) : String :=
  "import Matchmark.Trusted.Claim\n\n" ++
  "open Matchmark Matchmark.RV32\n\n" ++
  "def claim : Claim where\n" ++
  s!"  left := {list encoded c.left}\n" ++
  s!"  right := {list encoded c.right}\n" ++
  s!"  assume := {list cond c.assume}\n" ++
  s!"  mayDiffer := {list reg c.mayDiffer}\n" ++
  (if c.memory.isEmpty then "" else s!"  memory := {list part c.memory}\n") ++
  (if c.known.isEmpty then "" else s!"  known := {list known c.known}\n") ++ "\n"

/-- The statement for this verdict, up to and including `:= by`. -/
def statement : Verdict → String
  | .equivalent => "theorem verdict : claim.Equivalent := by\n"
  | .different => "theorem verdict : claim.Different := by\n"

/-- The whole statement file. Its proof is left open with `sorry`. -/
def source (c : Claim) (v : Verdict) : String :=
  header c ++ statement v ++ "  sorry\n"

/-- A claim for either supported processor, or a RISC-V claim with calls. -/
inductive AnyClaim
  | rv32 (claim : Claim)
  | armv6m (claim : Armv6M.Claim)
  | calls (claim : Calls.Claim)

def armReg (r : Armv6M.Reg) : String := s!"⟨{r.val}, by decide⟩"
def armHalfword (w : BitVec 16) : String := s!"0x{w.toHex}#16"
def armFlag : Armv6M.Flag → String
  | .n => ".n" | .z => ".z" | .c => ".c" | .v => ".v"
def armCond : Armv6M.Cond → String
  | .eq r v => s!".eq {armReg r} {word v}"
  | .below r v => s!".below {armReg r} {word v}"
  | .bit r i v => s!".bit {armReg r} ⟨{i.val}, by decide⟩ {v}"
  | .flag f v => s!".flag {armFlag f} {v}"

def armHeader (c : Armv6M.Claim) : String :=
  "import Matchmark.Trusted.ArmClaim\n\n" ++
  "open Matchmark.Armv6M\n\n" ++
  "def claim : Claim where\n" ++
  s!"  left := {list armHalfword c.left}\n" ++
  s!"  right := {list armHalfword c.right}\n" ++
  s!"  assume := {list armCond c.assume}\n" ++
  s!"  mayDiffer := {list armReg c.mayDiffer}\n" ++
  s!"  compareFlags := {c.compareFlags}\n" ++
  (if c.align then "  align := true\n" else "") ++ "\n"

/-! ## Claims with calls -/

/--
A Lean string with the same characters. Printable ASCII stays as it is, except for `"` and `\`. Every other character
below 0x10000 is written as `\uHHHH`, and a character above, which Lean cannot write in this way, stays as it is.
-/
def string (s : String) : String :=
  let hex (n : Nat) : String := String.ofList ((Nat.toDigits 16 (n + 0x10000)).drop 1)
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' || c = '\\' then "\\" ++ c.toString
    else if 0x20 ≤ c.toNat && c.toNat < 0x7f || 0x10000 ≤ c.toNat then c.toString
    else "\\u" ++ hex c.toNat) ++ "\""

/-- `.fill` -/
def use : Calls.Use → String
  | .read => ".read" | .write => ".write" | .fill => ".fill" | .scratch => ".scratch"

/-- `⟨10#5, 0x00000000#32, 4, .fill⟩` -/
def memory (p : Calls.Memory) : String :=
  "⟨" ++ reg p.reg ++ s!", {word p.offset}, {p.size}, {use p.use}⟩"

/-- A function with every field written out. -/
def function (f : Calls.Function) : String :=
  s!"\{ name := {string f.name}, left := {word f.left}, right := {word f.right}, args := {list reg f.args}, " ++
  s!"mayRead := {list reg f.mayRead}, results := {list reg f.results}, memory := {list memory f.memory}, " ++
  s!"assume := {list cond f.assume}, stack := {f.stack}, returns := {f.returns} }"

/-- `⟨0x00001000#32, [0xff010113#32, 0x8082#16]⟩` -/
def piece (p : Calls.Piece) : String :=
  s!"⟨{word p.start}, {list encoded p.code}⟩"

/-- The start of the statement file for a claim with calls. -/
def callsHeader (c : Calls.Claim) : String :=
  "import Matchmark.Trusted.Calls\n\n" ++
  "open Matchmark Matchmark.RV32\n\n" ++
  "def claim : Calls.Claim where\n" ++
  s!"  function := {function c.function}\n" ++
  s!"  left := {list piece c.left}\n" ++
  s!"  right := {list piece c.right}\n" ++
  s!"  calls := {list function c.calls}\n\n"

/-- The start of the statement file for any claim. -/
def headerFor : AnyClaim → String
  | .rv32 c => header c
  | .armv6m c => armHeader c
  | .calls c => callsHeader c

def sourceFor (c : AnyClaim) (v : Verdict) : String :=
  headerFor c ++ statement v ++ "  sorry\n"

end Challenge

end Matchmark
