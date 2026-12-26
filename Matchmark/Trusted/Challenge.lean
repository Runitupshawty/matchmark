/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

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

/-- `10#5` -/
def reg (r : Reg) : String := s!"{r.toNat}#5"

def list {α : Type} (item : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map item) ++ "]"

def cond : Cond → String
  | .eq r v => s!".eq {reg r} {word v}"
  | .below r v => s!".below {reg r} {word v}"

/-- The start of the statement file: the imports and the claim itself. -/
def header (c : Claim) : String :=
  "import Matchmark.Trusted.Claim\n\n" ++
  "open Matchmark Matchmark.RV32\n\n" ++
  "def claim : Claim where\n" ++
  s!"  left := {list word c.left}\n" ++
  s!"  right := {list word c.right}\n" ++
  s!"  assume := {list cond c.assume}\n" ++
  s!"  mayDiffer := {list reg c.mayDiffer}\n\n"

/-- The statement for this verdict, up to and including `:= by`. -/
def statement : Verdict → String
  | .equivalent => "theorem verdict : claim.Equivalent := by\n"
  | .different => "theorem verdict : claim.Different := by\n"

/-- The whole statement file. Its proof is left open with `sorry`. -/
def source (c : Claim) (v : Verdict) : String :=
  header c ++ statement v ++ "  sorry\n"

end Challenge

end Matchmark
