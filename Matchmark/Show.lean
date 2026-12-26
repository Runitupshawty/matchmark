/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.ClaimFile

/-! Claims and instructions in words. No verdict rests on this display. -/
set_option autoImplicit false
namespace Matchmark.Show
open RV32

def opName : Op → String
  | .add => "add" | .sub => "sub" | .sll => "sll" | .slt => "slt"
  | .sltu => "sltu" | .xor => "xor" | .srl => "srl" | .sra => "sra"
  | .or => "or" | .and => "and"

def signed (w : Word) : String :=
  if w.toNat >= 2147483648 then "-" ++ toString (4294967296 - w.toNat)
  else toString w.toNat

/-- One instruction word as assembly text, or a note that the model does not cover it. -/
def word (w : Word) : String :=
  let r := ClaimFile.regName
  match decode w with
  | none => "not covered by the model"
  | some .ret => "ret"
  | some (.reg op rd a b) => s!"{opName op} {r rd}, {r a}, {r b}"
  | some (.imm op rd a v) => s!"{if op == .sltu then "sltiu" else opName op ++ "i"} {r rd}, {r a}, {signed v}"
  | some (.lui rd v) =>
    let n := v.toNat / 4096
    let digits := (BitVec.ofNat 32 n).toHex.dropWhile (· == '0') |>.toString
    s!"lui {r rd}, 0x{if digits.isEmpty then "0" else digits}"

def showCond : Cond → String
  | .eq r v => s!"{ClaimFile.regName r} equals 0x{v.toHex}"
  | .below r v => s!"{ClaimFile.regName r} is below 0x{v.toHex} (unsigned)"

def showCode (name : String) (xs : List Word) : String :=
  name ++ ":\n" ++ String.join (xs.zipIdx.map fun (w, i) =>
    s!"  {i + 1}. {w.toHex}  {word w}\n")

def successor (a b : Reg) : Bool :=
  let x := ClaimFile.regName a
  let y := ClaimFile.regName b
  match x.toList.head?, y.toList.head? with
  | some ca, some cb =>
    if ca != cb || !(['a', 's', 't'].contains ca) then false
    else match (x.drop 1 |>.toString).toNat?, (y.drop 1 |>.toString).toNat? with
      | some i, some j => j == i + 1
      | _, _ => false
  | _, _ => false

partial def ranges : List Reg → List String
  | [] => []
  | first :: rest =>
    let rec collect (last : Reg) (remaining : List Reg) : Reg × List Reg :=
      match remaining with
      | next :: tail => if successor last next then collect next tail else (last, remaining)
      | [] => (last, [])
    let (last, remaining) := collect first rest
    let start := ClaimFile.regName first
    let text := if first == last then start else start ++ "-" ++ ClaimFile.regName last
    text :: ranges remaining

/-- The whole claim: code, inputs and what is compared. -/
def claim (c : Claim) : String :=
  showCode "Left" c.left ++ showCode "Right" c.right ++
  (if c.assume.isEmpty then "Every input counts.\n"
   else "Inputs count when " ++ " and ".intercalate (c.assume.map showCond) ++ ".\n") ++
  (if c.mayDiffer.isEmpty then "All final registers and the return address are compared.\n"
   else "The return address and final registers are compared, except " ++
     ", ".intercalate (ranges c.mayDiffer) ++ ".\n")
end Matchmark.Show
