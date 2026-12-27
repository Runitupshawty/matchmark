/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean.Data.Json
import Matchmark.Trusted.Challenge

/-!
# Claim files

Reads and writes the JSON files in which claims are given. `docs/claim-file.md` describes them.

This file is trusted: if it understood something else than what is written, a verdict would answer
another question than the one that was asked. So it never guesses. Unknown keys, keys given twice,
unknown registers and numbers that do not fit are errors.
-/

set_option autoImplicit false

namespace Matchmark.ClaimFile

open Lean (Json)
open RV32
open System (FilePath)

/-- The usual names of the registers `x0` to `x31`. -/
def names : List String := [
  "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1",
  "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
  "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6"]

def regName (r : Reg) : String := names[r.toNat]!

/-- The names `a0` to `a31`, and likewise for any other first part. -/
def numbered (start : String) : List String :=
  (List.range 32).map fun i => s!"{start}{i}"

/-- The register with this name, such as `a0`, `x10` or `fp`. -/
def register (name : String) : Except String Reg :=
  if name = "fp" then .ok 8#5
  else match names.idxOf? name <|> (numbered "x").idxOf? name with
    | some i => .ok (BitVec.ofNat 5 i)
    | none => .error s!"unknown register '{name}'"

/-- The registers meant by a name or by a range such as `t0-t6`. -/
def registers (s : String) : Except String (List Reg) :=
  match s.splitOn "-" with
  | [_] => return [← register s]
  | [first, last] =>
    let family := numbered (first.take 1).toString
    match family.idxOf? first, family.idxOf? last with
    | some i, some j =>
      if i ≤ j then ((family.take (j + 1)).drop i).mapM register
      else .error s!"the range '{s}' runs backwards"
    | _, _ => .error s!"'{s}' is not a range of registers such as t0-t6"
  | _ => .error s!"'{s}' is not a range of registers such as t0-t6"

/-- The value of a number written with digits of this base and nothing else. -/
def digits (base : Nat) (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (init := 0) fun n c => do
    let d ← "0123456789abcdef".toList.idxOf? c.toLower
    if d < base then some (n * base + d) else none

/-- A 32-bit number such as `7` or `0x80000000`. -/
def number (s : String) : Except String Word :=
  match if s.startsWith "0x" then digits 16 (s.drop 2).toString else digits 10 s with
  | some n =>
    if n < 2 ^ 32 then .ok (BitVec.ofNat 32 n) else .error s!"'{s}' does not fit in 32 bits"
  | none => .error s!"'{s}' is not a number such as 7 or 0x80000000"

/-- An instruction word such as `00b50533`. -/
def word (s : String) : Except String Word :=
  match digits 16 s, s.length with
  | some n, 8 => .ok (BitVec.ofNat 32 n)
  | _, _ => .error s!"'{s}' is not an instruction word of eight hexadecimal digits"

/-- The instruction words in a binary file. The lowest byte of each word comes first. -/
def words (bytes : ByteArray) : Except String (List Word) :=
  if bytes.isEmpty || bytes.size % 4 != 0 then
    .error s!"{bytes.size} bytes are not a whole number of instruction words"
  else
    .ok <| (List.range (bytes.size / 4)).map fun i =>
      let byte (n : Nat) : BitVec 8 := bytes[4 * i + n]!.toBitVec
      byte 3 ++ byte 2 ++ byte 1 ++ byte 0

def halfword (s : String) : Except String (BitVec 16) :=
  match digits 16 s, s.length with
  | some n, 4 => .ok (.ofNat 16 n)
  | _, _ => .error s!"'{s}' is not a halfword of four hexadecimal digits"

def halfwords (bytes : ByteArray) : Except String (List (BitVec 16)) :=
  if bytes.isEmpty || bytes.size % 2 != 0 then
    .error s!"{bytes.size} bytes are not a whole number of halfwords"
  else .ok <| (List.range (bytes.size / 2)).map fun i =>
    bytes[2 * i + 1]!.toBitVec ++ bytes[2 * i]!.toBitVec

/-- The lowest two bits say how long an instruction is: they are `11` in all those of 32 bits. -/
def isLong (h : BitVec 16) : Bool := h.extractLsb' 0 2 == 3#2

/-- An instruction as `objdump` prints it: `00b50533`, or `8082` for a 16-bit one. -/
def encoded (s : String) : Except String Encoded := do
  if s.length = 4 then
    let h ← halfword s
    if isLong h then throw s!"'{s}' is not a 16-bit instruction, because its lowest two bits are 11"
    return .half h
  let w ← (word s).mapError fun _ => s!"'{s}' is not an instruction of four or eight hexadecimal digits"
  unless isLong (w.setWidth 16) do
    throw s!"'{s}' is not a 32-bit instruction, because its lowest two bits are not 11"
  return .word w

/-- Splits halfwords into instructions, from the front. The lower half of a 32-bit one comes first. -/
def split : List (BitVec 16) → Except String (List Encoded)
  | [] => .ok []
  | low :: rest =>
    if isLong low then
      match rest with
      | high :: rest => return .word (high ++ low) :: (← split rest)
      | [] => .error "the code ends in the middle of a 32-bit instruction"
    else return .half low :: (← split rest)

/-- Says in which part of the file an error is. -/
def within {α : Type} (part : String) (x : Except String α) : Except String α :=
  x.mapError fun e => s!"{part}: {e}"

/-- Reads a string. -/
def text {α : Type} (read : String → Except String α) : Json → Except String α
  | .str s => read s
  | _ => .error "a string is needed here"

/-- Reads a list. -/
def list {α : Type} (read : Json → Except String α) : Json → Except String (List α)
  | .arr items =>
    items.toList.zipIdx.mapM fun (item, i) => within s!"entry {i + 1}" (read item)
  | _ => .error "a list is needed here"

/-- Reads an object that may have these keys and no others. The result looks up a key. -/
def object (keys : List String) : Json → Except String (String → Option Json)
  | .obj entries => do
    for (key, _) in entries.toList do
      unless keys.contains key do throw s!"unknown key '{key}'"
    return fun key => entries.get? key
  | _ => .error "an object is needed here"

/-- A condition such as `{"register": "a0", "below": "0x80000000"}`. -/
def condition (j : Json) : Except String Cond := do
  let get ← object ["register", "equals", "below"] j
  let some name := get "register" | throw "the key 'register' is missing"
  let reg ← text register name
  match get "equals", get "below" with
  | some value, none => return .eq reg (← text number value)
  | none, some value => return .below reg (← text number value)
  | _, _ => throw "exactly one of the keys 'equals' and 'below' is needed"

/-- Code: a list of instructions, or the path of a binary file, seen from `dir`. -/
def code {α : Type} (one : String → Except String α) (all : ByteArray → Except String (List α))
    (dir : FilePath) : Json → IO (Except String (List α))
  | .str path => do
    let bytes ← (IO.FS.readBinFile (dir / path)).toBaseIO
    return within s!"'{path}'" (bytes.mapError toString >>= all)
  | j => return list (text one) j

/-- The code of an RV32 claim. Only with `compressed` may it have 16-bit instructions. -/
def rv32Code (compressed : Bool) (dir : FilePath) (j : Json) : IO (Except String (List Encoded)) :=
  if compressed then code encoded (halfwords · >>= split) dir j
  else return (← code word words dir j).map (·.map .word)

/-- The parts of an RV32 claim. The code is still as written, because it may be in other files. -/
structure Parts where
  left : Json
  right : Json
  assume : List Cond
  mayDiffer : List Reg

/-- Reads everything but the code of an RV32 claim. -/
def parts (j : Json) : Except String Parts := do
  let get ← object ["format", "processor", "left", "right", "assume", "mayDiffer"] j
  let need (key : String) : Except String Json :=
    (get key).elim (.error s!"the key '{key}' is missing") .ok
  let optional {α : Type} (key : String) (read : Json → Except String (List α)) :=
    (get key).elim (.ok []) fun j => within key (read j)
  return {
    left := ← need "left"
    right := ← need "right"
    assume := ← optional "assume" (list condition)
    mayDiffer := (← optional "mayDiffer" (list (text registers))).flatten }

/-- The text of a claim file for this claim, with every instruction and register written out. -/
def render (c : Claim) : String :=
  let quote (s : String) := s!"\"{s}\""
  let list (items : List String) := "[" ++ ", ".intercalate items ++ "]"
  let cond (reg : Reg) (key : String) (value : Word) :=
    s!"\{\"register\": {quote (regName reg)}, {quote key}: {quote ("0x" ++ value.toHex)}}"
  let conds := c.assume.map fun
    | .eq reg value => cond reg "equals" value
    | .below reg value => cond reg "below" value
  "{\n" ++
  "  \"format\": 1,\n" ++
  s!"  \"processor\": {quote (if (c.left ++ c.right).any (·.size = 2) then "rv32ic" else "rv32i")},\n" ++
  s!"  \"left\": {list (c.left.map (quote ·.toHex))},\n" ++
  s!"  \"right\": {list (c.right.map (quote ·.toHex))},\n" ++
  s!"  \"assume\": {list conds},\n" ++
  s!"  \"mayDiffer\": {list (c.mayDiffer.map (quote <| regName ·))}\n" ++
  "}\n"


/-- Arm register names do not include the program counter. -/
def armRegister (name : String) : Except String Armv6M.Reg := do
  if name == "pc" || name == "r15" then
    throw "the program counter is not a register of a claim"
  let name := if name == "sp" then "r13" else if name == "lr" then "r14" else name
  match ((List.range 15).map (fun i => s!"r{i}")).idxOf? name with
  | some i => if h : i < 15 then return ⟨i, h⟩ else throw s!"unknown register '{name}'"
  | none => throw s!"unknown register '{name}'"

def armRegisters (name : String) : Except String (List Armv6M.Reg) := do
  match name.splitOn "-" with
  | [_] => return [← armRegister name]
  | [a, b] =>
    let first ← armRegister a
    let last ← armRegister b
    unless a.startsWith "r" && b.startsWith "r" do
      throw s!"'{name}' is not a range of registers such as r0-r3"
    if first.val > last.val then throw s!"the range '{name}' runs backwards"
    (List.range (last.val - first.val + 1)).mapM fun i => armRegister s!"r{first.val + i}"
  | _ => throw s!"'{name}' is not a range of registers such as r0-r3"

def armFlag : String → Except String Armv6M.Flag
  | "N" => .ok .n | "Z" => .ok .z | "C" => .ok .c | "V" => .ok .v
  | s => .error s!"unknown flag '{s}'; expected N, Z, C or V"

def bitValue (j : Json) : Except String Bool :=
  match j.getNat? with
  | .ok 0 => .ok false | .ok 1 => .ok true
  | _ => .error "equals must be the number 0 or 1"

def armCondition (j : Json) : Except String Armv6M.Cond := do
  let get ← object ["register", "equals", "below", "bit", "flag"] j
  match get "register", get "flag", get "bit", get "equals", get "below" with
  | some r, none, none, some v, none => return .eq (← text armRegister r) (← text number v)
  | some r, none, none, none, some v => return .below (← text armRegister r) (← text number v)
  | some r, none, some i, some v, none =>
    let index ← i.getNat?.mapError fun _ => "bit must be a whole number from 0 to 31"
    if h : index < 32 then return .bit (← text armRegister r) ⟨index, h⟩ (← bitValue v)
    else throw "bit must be a whole number from 0 to 31"
  | none, some f, none, some v, none => return .flag (← text armFlag f) (← bitValue v)
  | _, _, _, _, _ => throw "a condition needs register and exactly one of equals or below, register with bit and equals, or flag and equals"

/--
Reads either kind of claim, checking the format and processor before processor-specific keys. The
file is read only once, because a pipe gives its text only once.
-/
def loadAny (path : FilePath) : IO Challenge.AnyClaim := do
  let source ← IO.FS.readFile path
  let get {α : Type} (x : Except String α) : IO α := IO.ofExcept (within path.toString x)
  let j ← get (within "this is not valid JSON" (Json.parse source))
  match j.getObjVal? "format" with
  | .ok 1 => pure ()
  | .ok other => throw <| IO.userError s!"{path}: format {other.compress} is not supported, only format 1"
  | .error _ => throw <| IO.userError s!"{path}: the key 'format' is missing"
  let processor ← get (j.getObjVal? "processor" |>.mapError fun _ => "the key 'processor' is missing")
  let dir := path.parent.getD "."
  match processor with
  | .str "rv32i" | .str "rv32ic" =>
    let compressed := processor == .str "rv32ic"
    let p ← get (parts j)
    return .rv32 {
      left := ← get (within "left" (← rv32Code compressed dir p.left))
      right := ← get (within "right" (← rv32Code compressed dir p.right))
      assume := p.assume
      mayDiffer := p.mayDiffer }
  | .str "armv6-m" =>
    let fields ← get (object ["format", "processor", "left", "right", "assume", "mayDiffer", "compareFlags"] j)
    let need (key : String) : Except String Json :=
      (fields key).elim (.error s!"the key '{key}' is missing") .ok
    let optional {α : Type} (key : String) (read : Json → Except String (List α)) :=
      (fields key).elim (.ok []) fun x => within key (read x)
    let left ← get (need "left")
    let right ← get (need "right")
    let assume ← get (optional "assume" (list armCondition))
    let mayDiffer ← get (optional "mayDiffer" (list (text armRegisters)))
    let compareFlags ← get <| (fields "compareFlags").elim (.ok false) fun x =>
      within "compareFlags" (x.getBool?.mapError fun _ => "true or false is needed")
    return .armv6m {
      left := ← get (within "left" (← code halfword halfwords dir left))
      right := ← get (within "right" (← code halfword halfwords dir right))
      assume, mayDiffer := mayDiffer.flatten, compareFlags }
  | other => throw <| IO.userError s!"{path}: processor {other.compress} is not supported, only \"rv32i\", \"rv32ic\" or \"armv6-m\""


def armRegName (r : Armv6M.Reg) : String :=
  if r.val == 13 then "sp" else if r.val == 14 then "lr" else s!"r{r.val}"

def armFlagName : Armv6M.Flag → String
  | .n => "N" | .z => "Z" | .c => "C" | .v => "V"

def renderArm (c : Armv6M.Claim) : String :=
  let quote (s : String) := s!"\"{s}\""
  let list (items : List String) := "[" ++ ", ".intercalate items ++ "]"
  let conds := c.assume.map fun
    | .eq reg value => s!"\{\"register\": {quote (armRegName reg)}, \"equals\": {quote ("0x" ++ value.toHex)}}"
    | .below reg value => s!"\{\"register\": {quote (armRegName reg)}, \"below\": {quote ("0x" ++ value.toHex)}}"
    | .bit reg index value => s!"\{\"register\": {quote (armRegName reg)}, \"bit\": {index.val}, \"equals\": {if value then 1 else 0}}"
    | .flag flag value => s!"\{\"flag\": {quote (armFlagName flag)}, \"equals\": {if value then 1 else 0}}"
  "{\n" ++
  "  \"format\": 1,\n" ++
  "  \"processor\": \"armv6-m\",\n" ++
  s!"  \"left\": {list (c.left.map (quote ·.toHex))},\n" ++
  s!"  \"right\": {list (c.right.map (quote ·.toHex))},\n" ++
  s!"  \"assume\": {list conds},\n" ++
  s!"  \"mayDiffer\": {list (c.mayDiffer.map (quote <| armRegName ·))},\n" ++
  s!"  \"compareFlags\": {c.compareFlags}\n" ++
  "}\n"

def renderAny : Challenge.AnyClaim → String
  | .rv32 c => render c
  | .armv6m c => renderArm c

end Matchmark.ClaimFile
