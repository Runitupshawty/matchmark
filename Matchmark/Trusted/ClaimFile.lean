/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim
import Lean.Data.Json

/-! Reading and writing claim files. This file is trusted. -/
set_option autoImplicit false
namespace Matchmark.ClaimFile
open System (FilePath)
open Lean RV32

def names : Array String := #["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2",
  "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
  "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
  "t3", "t4", "t5", "t6"]

def regName (r : Reg) : String := names[r.toNat]!

def register (s : String) : Except String Reg := do
  if s == "fp" then return 8
  if let some i := names.toList.idxOf? s then return BitVec.ofNat 5 i
  if s.startsWith "x" then
    let tail := s.drop 1 |>.toString
    if let some n := tail.toNat? then
      if n < 32 && tail == toString n then return BitVec.ofNat 5 n
  throw s!"unknown register '{s}'"

def digit (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hex (s : String) : Option Nat := do
  if s.isEmpty then none else
    s.toList.foldlM (fun n c => do return n * 16 + (← digit c)) 0

def need {α : Type} (error : String) : Option α → Except String α
  | some x => .ok x
  | none => .error error

def number (s : String) : Except String Word := do
  let n ← if s.startsWith "0x" then need "invalid hexadecimal number" (hex (s.drop 2 |>.toString))
    else need "invalid decimal number" s.toNat?
  if n >= 4294967296 then throw "number does not fit in 32 bits"
  return BitVec.ofNat 32 n

def word (s : String) : Except String Word := do
  if s.length != 8 then throw "instruction word must have exactly eight hexadecimal digits"
  let n ← need "instruction word must contain hexadecimal digits" (hex s)
  return BitVec.ofNat 32 n

def keys (j : Json) (allowed : List String) (where_ : String) : Except String Unit := do
  let o ← j.getObj?.mapError (fun _ => s!"{where_} must be an object")
  for (k, _) in o.toList do
    unless allowed.contains k do throw s!"{where_}: unknown key '{k}'"

def required (j : Json) (k : String) (where_ : String) : Except String Json :=
  j.getObjVal? k |>.mapError (fun _ => s!"{where_}: missing key '{k}'")

def str (j : Json) (where_ : String) : Except String String :=
  j.getStr?.mapError (fun _ => s!"{where_} must be a string")

def array (j : Json) (where_ : String) : Except String (Array Json) :=
  j.getArr?.mapError (fun _ => s!"{where_} must be a list")

def located {α : Type} (where_ : String) (x : Except String α) : Except String α :=
  x.mapError (fun e => s!"{where_}: {e}")

def condition (j : Json) (i : Nat) : Except String Cond := do
  let loc := s!"assume entry {i + 1}"
  keys j ["register", "equals", "below"] loc
  let r ← located loc (register (← str (← required j "register" loc) s!"{loc}.register"))
  match j.getObjVal? "equals", j.getObjVal? "below" with
  | .ok v, .error _ => return .eq r (← located loc (number (← str v s!"{loc}.equals")))
  | .error _, .ok v => return .below r (← located loc (number (← str v s!"{loc}.below")))
  | _, _ => throw s!"{loc} must have exactly one of equals and below"

def range (s : String) : Except String (List Reg) := do
  match s.splitOn "-" with
  | [one] => return [← register one]
  | [first, last] =>
    let a ← register first
    let b ← register last
    let family (s : String) : Option (Char × Nat) := do
      let c ← s.toList.head?
      if !(['a', 's', 't', 'x'].contains c) then none else do
        let n ← (s.drop 1 |>.toString).toNat?
        if s != String.singleton c ++ toString n then none else some (c, n)
    match family first, family last with
    | some (fa, na), some (fb, nb) =>
      if fa != fb || na > nb then throw s!"invalid register range '{s}'"
      let _ := (a, b)
      (List.range (nb - na + 1)).mapM fun i => register (String.singleton fa ++ toString (na + i))
    | _, _ => throw s!"invalid register range '{s}'"
  | _ => throw s!"invalid register range '{s}'"

def words (path : FilePath) (j : Json) (loc : String) : IO (List Word) := do
  match j with
  | .arr xs =>
    let parsed := xs.toList.zipIdx |>.mapM fun (v, i) => do
      let p := s!"{loc} word {i + 1}"
      located p (word (← str v p))
    IO.ofExcept (parsed.mapError IO.userError)
  | .str name =>
    if (FilePath.mk name).isAbsolute then
      throw <| IO.userError s!"{loc}: binary file path must be relative to the claim file"
    let file := (path.parent.getD ".") / name
    let bytes ← try IO.FS.readBinFile file catch e =>
      throw <| IO.userError s!"{loc}: cannot read binary file '{name}': {e}"
    if bytes.size == 0 then throw <| IO.userError s!"{loc}: binary file '{name}' is empty"
    if bytes.size % 4 != 0 then throw <| IO.userError s!"{loc}: binary file '{name}' is not a multiple of four bytes"
    return (List.range (bytes.size / 4)).map fun i =>
      BitVec.ofNat 32 ((bytes[i*4]!).toNat + (bytes[i*4+1]!).toNat * 256 +
        (bytes[i*4+2]!).toNat * 65536 + (bytes[i*4+3]!).toNat * 16777216)
  | _ => throw <| IO.userError s!"{loc} must be a list of words or a binary file path"

/-- Reads a claim file. Duplicate keys are rejected by Lean's JSON parser. -/
def load (path : FilePath) : IO Claim := do
  let source ← IO.FS.readFile path
  let j ← IO.ofExcept ((Json.parse source).mapError (fun e => IO.userError s!"claim file JSON: {e}"))
  let parsed : Except String (Json × Json × List Cond × List Reg) := do
    keys j ["format", "processor", "left", "right", "assume", "mayDiffer"] "claim"
    let f ← required j "format" "claim"
    if f != (1 : Json) then throw "format must be 1"
    let p ← str (← required j "processor" "claim") "processor"
    if p != "rv32i" then throw "processor must be rv32i"
    let l ← required j "left" "claim"
    let r ← required j "right" "claim"
    let assumptions ← match j.getObjVal? "assume" with
      | .error _ => pure []
      | .ok x => (← array x "assume").toList.zipIdx.mapM fun (v, i) => condition v i
    let different ← match j.getObjVal? "mayDiffer" with
      | .error _ => pure []
      | .ok x => do
        let entries ← (← array x "mayDiffer").toList.zipIdx.mapM fun (v, i) => do
          let loc := s!"mayDiffer entry {i + 1}"
          located loc (range (← str v loc))
        pure entries.flatten
    return (l, r, assumptions, different)
  let (l, r, assume, mayDiffer) ← IO.ofExcept (parsed.mapError IO.userError)
  return { left := ← words path l "left", right := ← words path r "right", assume, mayDiffer }

def quoted (s : String) : String := (Json.str s).compress

def renderCond : Cond → String
  | .eq r v => "{\"register\": " ++ quoted (regName r) ++ ", \"equals\": " ++ quoted ("0x" ++ v.toHex) ++ "}"
  | .below r v => "{\"register\": " ++ quoted (regName r) ++ ", \"below\": " ++ quoted ("0x" ++ v.toHex) ++ "}"

def renderList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-- The same claim with every instruction and register spelled out. -/
def render (c : Claim) : String :=
  "{\n  \"format\": 1,\n  \"processor\": \"rv32i\",\n" ++
  s!"  \"left\": {renderList (c.left.map fun w => quoted w.toHex)},\n" ++
  s!"  \"right\": {renderList (c.right.map fun w => quoted w.toHex)},\n" ++
  s!"  \"assume\": {renderList (c.assume.map renderCond)},\n" ++
  s!"  \"mayDiffer\": {renderList (c.mayDiffer.map fun r => quoted (regName r))}\n" ++ "}\n"
end Matchmark.ClaimFile
