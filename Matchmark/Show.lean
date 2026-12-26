/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.ClaimFile

/-!
# Claims in words

What an answer says about its question: the inputs, the registers and the code. A mistake here does not
change a verdict, but it tells people that the verdict is about something else.
-/

set_option autoImplicit false

namespace Matchmark.Show

open RV32

def opName : Op → String
  | .add => "add" | .sub => "sub" | .sll => "sll" | .slt => "slt" | .sltu => "sltu"
  | .xor => "xor" | .srl => "srl" | .sra => "sra" | .or => "or" | .and => "and"

/-- An instruction as assembly text. -/
def word (w : Word) : String :=
  let reg := ClaimFile.regName
  match decode w with
  | none => "(not covered by the model)"
  | some .ret => "ret"
  | some (.branch c a b offset) =>
    let name := match c with
      | .eq => "beq" | .ne => "bne" | .lt => "blt" | .ge => "bge" | .ltu => "bltu" | .geu => "bgeu"
    s!"{name} {reg a}, {reg b}, {offset.toInt}"
  | some (.jump offset) => s!"j {offset.toInt}"
  | some (.reg op rd rs1 rs2) => s!"{opName op} {reg rd}, {reg rs1}, {reg rs2}"
  | some (.imm op rd rs1 value) =>
    let name := if op = .sltu then "sltiu" else opName op ++ "i"
    s!"{name} {reg rd}, {reg rs1}, {value.toInt}"
  | some (.lui rd value) =>
    s!"lui {reg rd}, 0x{String.ofList (Nat.toDigits 16 (value.toNat / 4096))}"

/-- Register names, with runs such as `t0`, `t1`, `t2` written as `t0-t2`. -/
def registers (regs : List Reg) : String :=
  let follows (a b : String) : Bool :=
    match (a.drop 1).toString.toNat? with
    | some n => b == s!"{a.take 1}{n + 1}"
    | none => false
  let runs := regs.foldl (init := []) fun (runs : List (String × String)) reg =>
    let name := ClaimFile.regName reg
    match runs with
    | (first, last) :: rest =>
      if follows last name then (first, name) :: rest else (name, name) :: runs
    | [] => [(name, name)]
  ", ".intercalate <| runs.reverse.map fun (first, last) =>
    if first = last then first else s!"{first}-{last}"

/-- Which inputs count. -/
def inputs (c : Claim) : String :=
  let conds := c.assume.map fun
    | .eq reg value => s!"{ClaimFile.regName reg} = 0x{value.toHex}"
    | .below reg value => s!"{ClaimFile.regName reg} below 0x{value.toHex} (unsigned)"
  if conds.isEmpty then "every input" else "every input with " ++ " and ".intercalate conds

/-- What has to be the same at the end. -/
def compared (c : Claim) : String :=
  "the return address and all registers" ++
    if c.mayDiffer.isEmpty then "" else s!" except {registers c.mayDiffer}"

/-- What the registers hold when the code is entered. Registers that are not listed hold zero. -/
def input (values : List (Reg × Word)) : String :=
  if values.isEmpty then "all registers 0"
  else ", ".intercalate (values.map fun (reg, value) =>
    s!"{ClaimFile.regName reg} = 0x{value.toHex}") ++ ", all other registers 0"

/-- Both pieces of code, one instruction per line. -/
def code (c : Claim) : String :=
  let side (name : String) (words : List Word) :=
    name :: words.map fun w => s!"  {w.toHex}  {word w}"
  "\n".intercalate (side "Left:" c.left ++ side "Right:" c.right)

/-- What a verdict on this claim is about. -/
def scope (c : Claim) : String :=
  s!"Inputs: {inputs c}\nCompared: {compared c}"

/-- The whole claim. -/
def claim (c : Claim) : String :=
  s!"{code c}\n{scope c}\n"

end Matchmark.Show
