/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean.Data.Json
import Matchmark.Trusted.Variables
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

/--
Names come from the files. A character that could start a new line, move the cursor or reorder the text
is written as `?`, so that a name cannot pose as a line of the output.
-/
def printable (line : String) : String :=
  line.map fun c =>
    let n := c.val
    if n < 32 || (127 ≤ n && n < 160) || (0x2028 ≤ n && n ≤ 0x202e) || (0x2066 ≤ n && n ≤ 0x2069) then '?'
    else c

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

/--
A named part of memory. `use` reads what its `access` says, which depends on the kind of claim. What the part
`holds` is returned as it is written, because it can name a file.
-/
def namedPart {α : Type} (use : String → Except String α) (j : Json) :
    Except String (String × Reg × Word × Nat × α × Option Json) := do
  let get ← object ["name", "at", "bytes", "access", "offset", "holds"] j
  let need (key : String) : Except String Json :=
    (get key).elim (.error s!"the key '{key}' is missing") .ok
  let name ← (← need "name").getStr?
  if name.isEmpty then throw "name must not be empty"
  let reg ← text register (← need "at")
  let size ← (← need "bytes").getNat?.mapError fun _ => "bytes must be a whole number from 1 to 4294967296"
  unless size > 0 && size ≤ 2 ^ 32 do throw "bytes must be a whole number from 1 to 4294967296"
  let access ← use (← (← need "access").getStr?)
  let offset ← match get "offset" with
    | none => pure 0#32
    | some (.str s) => number s
    | some j => do
      let i ← j.getInt?.mapError fun _ => "offset must be a whole number from -2147483648 to 4294967295"
      unless i ≥ -2147483648 && i ≤ 4294967295 do
        throw "offset must be a whole number from -2147483648 to 4294967295"
      pure (BitVec.ofInt 32 i)
  return (name, reg, offset, size, access, get "holds")

/-- A named part, before names are resolved in conditions, and what it holds as it is written. -/
def memoryPart (j : Json) : Except String (String × Part × Option Json) := do
  let (name, reg, offset, size, access, holds) ← namedPart (fun
    | "read" => .ok Access.read
    | "write" => .ok Access.write
    | "scratch" => .ok Access.scratch
    | _ => .error "access must be read, write or scratch") j
  return (name, ⟨reg, offset, size, access⟩, holds)

/-- Words as bytes in memory: the lowest byte of each word comes first. -/
def wordBytes (words : List Word) : List (BitVec 8) :=
  words.flatMap fun w => (List.range 4).map fun i => w.extractLsb' (8 * i) 8

/--
The numbers that a part holds: a list of words such as `"0xedb88320"`, or `{"file": "table.bin"}`, a binary file
whose bytes are those of the part. The path is seen from `dir`. The numbers have to fill the part exactly.
-/
def holds (dir : FilePath) (p : Part) (j : Json) : IO (Except String Known) := do
  let bytes ← match j with
    | .arr _ => pure (list (text number) j |>.map wordBytes)
    | .obj _ => match object ["file"] j with
      | .error e => pure (.error e)
      | .ok get => match get "file" with
        | some (.str path) =>
          let read ← (IO.FS.readBinFile (dir / path)).toBaseIO
          pure (within s!"'{path}'" (read.mapError toString |>.map (·.toList.map (·.toBitVec))))
        | some _ => pure (.error "file: a string is needed here")
        | none => pure (.error "the key 'file' is missing")
    | _ => pure (.error "a list of words or {\"file\": ...} is needed here")
  return bytes >>= fun bytes =>
    if bytes.length != p.size then
      .error s!"the numbers have {bytes.length} bytes, and the part has {p.size}; they have to fill it exactly"
    else if p.size % 4 != 0 then .error s!"the part has {p.size} bytes, which are not a whole number of words"
    else .ok ⟨p.reg, p.offset, bytes⟩

/-- Two parts of one list cannot have one name. -/
def partNames (names : List String) : Except String Unit := do
  for (name, i) in names.zipIdx do
    if (names.take i).contains name then
      throw s!"memory: entry {i + 1}: part name '{name}' is used twice"

def conditionV2 (parts : List (String × Part)) (j : Json) : Except String Cond := do
  let get ← object ["register", "equals", "below", "multipleOf", "signed", "apart"] j
  let oneOf := "a condition needs exactly one of equals, below, multipleOf, signed or apart"
  if let some bits := get "signed" then
    if ["equals", "below", "multipleOf", "apart"].any (get · |>.isSome) then throw oneOf
    let some r := get "register" | throw "the key 'register' is missing"
    let reg ← text register r
    let width := "signed must be 8 or 16"
    let bits ← bits.getNat?.mapError fun _ => width
    unless bits = 8 || bits = 16 do throw width
    return .signed reg bits
  match get "apart", get "register", get "equals", get "below", get "multipleOf" with
  | some names, none, none, none, none =>
    let names ← list (text pure) names
    let [a, b] := names | throw "apart needs exactly two part names"
    let some a := parts.lookup a | throw s!"unknown part '{a}'"
    let some b := parts.lookup b | throw s!"unknown part '{b}'"
    if a = b then throw "a part cannot be apart from itself"
    return .apart a b
  | none, some r, none, none, some n =>
    let reg ← text register r
    let n ← n.getNat?.mapError fun _ => "multipleOf must be a power of two from 1 to 2147483648"
    unless (List.range 32).any (fun i => n == 2 ^ i) do
      throw "multipleOf must be a power of two from 1 to 2147483648"
    return .multipleOf reg n
  | none, none, none, none, some _ => throw "the key 'register' is missing"
  | none, _, _, _, none => condition j
  | _, _, _, _, _ => throw oneOf

/-- Code: a list of instructions, or the path of a binary file, seen from `dir`. -/
def code {α : Type} (one : String → Except String α) (all : ByteArray → Except String (List α))
    (dir : FilePath) : Json → IO (Except String (List α))
  | .str path => do
    let bytes ← (IO.FS.readBinFile (dir / path)).toBaseIO
    return within s!"'{path}'" (bytes.mapError toString >>= all)
  | j => return list (text one) j

/-- The code of a RISC-V claim. Only with `compressed` may it have 16-bit instructions. -/
def rv32Code (compressed : Bool) (dir : FilePath) (j : Json) : IO (Except String (List Encoded)) :=
  if compressed then code encoded (halfwords · >>= split) dir j
  else return (← code word words dir j).map (·.map .word)

/-- The parts of a RISC-V claim. The code is still as written, because it may be in other files. -/
structure Parts where
  left : Json
  right : Json
  assume : List Cond
  mayDiffer : List Reg
  memory : List Part := []
  /-- the parts that hold given numbers, with their names and the numbers as they are written -/
  holds : List (String × Part × Json) := []

/-- Reads everything but the code and the numbers in memory of a RISC-V claim. -/
def parts (j : Json) (format : Nat := 1) : Except String Parts := do
  let keys := ["format", "processor", "left", "right", "assume", "mayDiffer"] ++ if format == 2 then ["memory"] else []
  let get ← object keys j
  let need (key : String) : Except String Json :=
    (get key).elim (.error s!"the key '{key}' is missing") .ok
  let optional {α : Type} (key : String) (read : Json → Except String (List α)) :=
    (get key).elim (.ok []) fun j => within key (read j)
  let named ← optional "memory" (list memoryPart)
  partNames (named.map Prod.fst)
  let memory := named.map fun (name, part, _) => (name, part)
  return {
    left := ← need "left"
    right := ← need "right"
    assume := ← optional "assume" (list (if format == 2 then conditionV2 memory else condition))
    mayDiffer := (← optional "mayDiffer" (list (text registers))).flatten
    memory := memory.map Prod.snd
    holds := named.filterMap fun (name, part, holds) => holds.map ((name, part, ·)) }

/-- The first instruction that only processors with the M extension have, and the side it is on. -/
def firstM (c : Claim) : Option String :=
  let on (side : String) (code : List Encoded) : Option String :=
    (code.zipIdx.find? (·.1.needsM)).map fun (it, i) => s!"instruction {i + 1} of the {side} code, {it.toHex}"
  on "left" c.left <|> on "right" c.right

/--
The text of a claim file for this claim, with every instruction and register written out. It names the
smallest processor that has all of the instructions.
-/
def render (c : Claim) : String :=
  let quote (s : String) := s!"\"{s}\""
  let list (items : List String) := "[" ++ ", ".intercalate items ++ "]"
  let cond (reg : Reg) (key : String) (value : Word) :=
    s!"\{\"register\": {quote (regName reg)}, {quote key}: {quote ("0x" ++ value.toHex)}}"
  let partName (p : Part) := match c.memory.idxOf? p with
    | some i => s!"part{i + 1}"
    | none => "missing-part"
  let conds := c.assume.map fun
    | .eq reg value => cond reg "equals" value
    | .below reg value => cond reg "below" value
    | .multipleOf reg n => s!"\{\"register\": {quote (regName reg)}, \"multipleOf\": {n}}"
    | .signed reg bits => s!"\{\"register\": {quote (regName reg)}, \"signed\": {bits}}"
    | .apart a b => s!"\{\"apart\": [{quote (partName a)}, {quote (partName b)}]}"
  -- the known bytes go with the parts in their order; those that fit no part are written where loading refuses them
  let (memory, unwritten) := c.memory.zipIdx.foldl (init := ([], c.known)) fun (written, known) (p, i) =>
    let access := match p.access with | .read => "read" | .write => "write" | .scratch => "scratch"
    let (holds, known) := match known with
      | k :: rest =>
        if k.reg == p.reg && k.offset == p.offset && k.bytes.length == p.size && p.size % 4 == 0 then
          let words := (List.range (p.size / 4)).map fun w =>
            let byte (n : Nat) : BitVec 8 := k.bytes.getD (4 * w + n) 0
            quote ("0x" ++ (byte 3 ++ byte 2 ++ byte 1 ++ byte 0).toHex)
          (s!", \"holds\": {list words}", rest)
        else ("", known)
      | [] => ("", known)
    let at_ := quote (regName p.reg)
    (written ++ [s!"\{\"name\": {quote s!"part{i + 1}"}, \"at\": {at_}, \"bytes\": {p.size}, " ++
      s!"\"access\": {quote access}, \"offset\": {p.offset.toInt}{holds}}"], known)
  let format2 := !c.memory.isEmpty || c.assume.any (fun | .multipleOf .. | .signed .. | .apart .. => true | _ => false)
  let processor := "rv32i" ++ (if (firstM c).isSome then "m" else "") ++
    (if (c.left ++ c.right).any (·.size == 2) then "c" else "")
  "{\n" ++
  s!"  \"format\": {if format2 then 2 else 1},\n" ++
  s!"  \"processor\": {quote processor},\n" ++
  s!"  \"left\": {list (c.left.map (quote ·.toHex))},\n" ++
  s!"  \"right\": {list (c.right.map (quote ·.toHex))},\n" ++
  (if format2 then s!"  \"memory\": {list memory},\n" else "") ++
  s!"  \"assume\": {list conds},\n" ++
  s!"  \"mayDiffer\": {list (c.mayDiffer.map (quote <| regName ·))}" ++
  (if unwritten.isEmpty then "" else s!",\n  \"known bytes that fit no part\": {unwritten.length}") ++
  "\n}\n"


/-- A function of a claim with calls: the one that is compared, or one that is only named. -/
def function (j : Json) : Except String Variables.Function := do
  let get ← object ["name", "left", "right", "arguments", "mayRead", "results", "memory", "assume", "stack",
    "returns", "addressArgs", "addressResults"] j
  let need {α : Type} (key : String) (read : Json → Except String α) : Except String α :=
    (get key).elim (.error s!"the key '{key}' is missing") fun x => within key (read x)
  let optional {α : Type} (key : String) (absent : α) (read : Json → Except String α) : Except String α :=
    (get key).elim (.ok absent) fun x => within key (read x)
  let several (x : Json) : Except String (List Reg) := return (← list (text registers) x).flatten
  let name ← need "name" (text fun s => if s.isEmpty then .error "name must not be empty" else .ok s)
  let memory ← optional "memory" [] (list fun x => do
    let (name, reg, offset, size, use, holds) ← namedPart (fun
      | "read" => .ok Calls.Use.read
      | "write" => .ok .write
      | "fill" => .ok .fill
      | "scratch" => .ok .scratch
      | _ => .error "access must be read, write, fill or scratch") x
    if holds.isSome then throw "holds: a claim with calls cannot give the numbers in memory"
    return (name, reg, offset, size, use))
  partNames (memory.map Prod.fst)
  -- a condition only asks where a part is, not what the function does with it
  let places : List (String × Part) := memory.map fun (name, reg, offset, size, _) => (name, ⟨reg, offset, size, .read⟩)
  return {
    name
    left := ← need "left" (text number)
    right := ← need "right" (text number)
    args := ← need "arguments" several
    mayRead := ← optional "mayRead" [] several
    results := ← need "results" several
    memory := memory.map fun (_, reg, offset, size, use) => ⟨reg, offset, size, use⟩
    assume := ← optional "assume" [] (list (conditionV2 places))
    stack := ← optional "stack" 0 fun x => match x.getNat? with
      | .ok n => if n < 2 ^ 32 then .ok n else .error "a whole number from 0 to 4294967295 is needed"
      | .error _ => .error "a whole number from 0 to 4294967295 is needed"
    returns := ← optional "returns" true fun x => x.getBool?.mapError fun _ => "true or false is needed"
    addressArgs := ← optional "addressArgs" [] several
    addressResults := ← optional "addressResults" [] several }

/-- The pieces of code of one side, each with the address of its first byte. -/
def pieces (compressed : Bool) (dir : FilePath) : Json → ExceptT String IO (List Calls.Piece)
  | .arr items => items.toList.zipIdx.mapM fun (item, i) => ExceptT.adapt (s!"entry {i + 1}: " ++ ·) do
    let get ← ExceptT.mk (pure (object ["at", "code"] item))
    let some start := get "at" | throw "the key 'at' is missing"
    let some code := get "code" | throw "the key 'code' is missing"
    return {
      start := ← ExceptT.mk (pure (within "at" (text number start)))
      code := ← ExceptT.mk (within "code" <$> rv32Code compressed dir code) }
  | _ => throw "a list is needed here"

/-- The address behind the last byte of a piece. It does not wrap around. -/
def pieceEnd (p : Calls.Piece) : Nat := p.start.toNat + (p.code.map (·.size)).sum

/--
A processor jumps only to a multiple of two, and without 16-bit instructions, so without `compressed`, only to a
multiple of four.
-/
def aligned (compressed : Bool) (what : String) (address : RV32.Word) : Except String Unit := do
  let (size, word, having) := if compressed then (2, "two", "with") else (4, "four", "without")
  unless address.toNat % size == 0 do
    throw s!"{what} 0x{address.toHex} is not a multiple of {word}, as it has to be {having} 16-bit instructions"

/-- Refuses pieces that leave open which instruction is at an address. -/
def placed (compressed : Bool) (code : List Calls.Piece) : Except String Unit := do
  for (p, i) in code.zipIdx do
    within s!"entry {i + 1}" do
      if p.code.isEmpty then throw "a piece of code needs at least one instruction"
      aligned compressed "at: the address" p.start
      if pieceEnd p > 2 ^ 32 then throw "the code goes past the last address"
      for (q, k) in (code.take i).zipIdx do
        if p.start.toNat < pieceEnd q && q.start.toNat < pieceEnd p then
          throw s!"the code overlaps that of entry {k + 1}"

/-- What the parts of a claim with calls have to be to each other. -/
def fits (compressed : Bool) (c : Calls.Claim) : Except String Unit := do
  within "left" (placed compressed c.left)
  within "right" (placed compressed c.right)
  let f := c.function
  unless f.returns do throw "function: returns: the function that is compared cannot be one that never returns"
  unless c.left.any (·.start == f.left) do throw s!"function: left: no piece of code begins at 0x{f.left.toHex}"
  unless c.right.any (·.start == f.right) do throw s!"function: right: no piece of code begins at 0x{f.right.toHex}"
  for (g, i) in c.calls.zipIdx do
    within s!"calls: entry {i + 1}" do
      aligned compressed "left: the address" g.left
      aligned compressed "right: the address" g.right
      for h in c.calls.take i do
        if h.name == g.name then throw s!"the name '{printable g.name}' is used twice"
        if h.left == g.left then throw s!"the left address 0x{g.left.toHex} is used twice"
        if h.right == g.right then throw s!"the right address 0x{g.right.toHex} is used twice"
      for (side, code, at_) in [("left", c.left, g.left), ("right", c.right, g.right)] do
        if code.any (fun p => p.start.toNat ≤ at_.toNat && at_.toNat < pieceEnd p) then
          throw s!"'{printable g.name}' begins inside of the {side} code of the claim, at 0x{at_.toHex}"

/-- The claim as one with calls, without what it says about moved variables. -/
def unmoved (c : Variables.Claim) : Calls.Claim :=
  { function := c.function.toFunction, left := c.left, right := c.right, calls := c.calls.map (·.toFunction) }

/--
What the definitions of `Variables.lean` take for granted about the variables. A claim without it would be one about
which nothing can be said, or would mean something else than what is written: a word that does not fit into its
variable or that is in code would not count, and a variable that goes past the last address would go on at the first
one.
-/
def variablesFit (c : Variables.Claim) : Except String Unit := do
  for (x, i) in c.variables.zipIdx do
    within s!"variables: entry {i + 1}" do
      for (side, start, code) in [("left", x.left, c.left), ("right", x.right, c.right)] do
        if start.toNat + x.size > 2 ^ 32 then throw s!"{side}: the {x.size} bytes go past the last address"
        for (p, k) in code.zipIdx do
          if start.toNat < pieceEnd p && p.start.toNat < start.toNat + x.size then
            throw s!"{side}: the variable has a byte in the code of the claim, in entry {k + 1} of '{side}'"
      for (y, k) in (c.variables.take i).zipIdx do
        if y.name == x.name then throw s!"name: entry {k + 1} has the same name"
        for (side, mine, other) in [("left", x.left, y.left), ("right", x.right, y.right)] do
          if mine.toNat < other.toNat + y.size && other.toNat < mine.toNat + x.size then
            throw s!"{side}: the variable shares a byte with entry {k + 1}"
      for (g, k) in c.calls.zipIdx do
        for (side, start, function) in [("left", x.left, g.left), ("right", x.right, g.right)] do
          if x.kind != .code && start.toNat ≤ function.toNat && function.toNat < start.toNat + x.size then
            throw s!"{side}: entry {k + 1} of 'calls' begins in this variable, so its kind has to be code"
      unless x.kind != .code || x.addresses.isEmpty do
        throw "addresses: a variable of the kind code has no words that hold an address"
      for (o, j) in x.addresses.zipIdx do
        within s!"addresses: entry {j + 1}" do
          unless o + 4 ≤ x.size do
            throw s!"the 4 bytes from byte {o} do not fit into the {x.size} bytes of the variable"
          for (p, k) in (x.addresses.take j).zipIdx do
            if o < p + 4 && p < o + 4 then throw s!"the word shares a byte with that of entry {k + 1}"

/-- A register holds an address only if the function reads it, or returns something in it. -/
def addressesFit (f : Variables.Function) : Except String Unit := do
  for r in f.addressArgs do
    unless f.args.contains r || f.mayRead.contains r do
      throw s!"addressArgs: '{regName r}' is neither in 'arguments' nor in 'mayRead'"
  for r in f.addressResults do
    unless f.results.contains r do throw s!"addressResults: '{regName r}' is not in 'results'"

/-- What the parts of a claim that may name moved variables have to be to each other. -/
def movedFits (compressed : Bool) (c : Variables.Claim) : Except String Unit := do
  fits compressed (unmoved c)
  within "function" (addressesFit c.function)
  for (f, i) in c.calls.zipIdx do
    within s!"calls: entry {i + 1}" (addressesFit f)
  variablesFit c

/-- The claim says something that a claim with calls cannot say. -/
def moved (c : Variables.Claim) : Bool :=
  !c.variables.isEmpty || c.gp.isSome ||
    (c.function :: c.calls).any fun f => !f.addressArgs.isEmpty || !f.addressResults.isEmpty

/-- What a variable holds. -/
def kind : String → Except String Variables.Kind
  | "data" => .ok .data
  | "constant" => .ok .constant
  | "code" => .ok .code
  | _ => .error "data, constant or code is needed"

/-- A variable, a constant or a function that has its own address on each side. -/
def variableEntry (j : Json) : Except String Variables.Variable := do
  let get ← object ["name", "left", "right", "bytes", "kind", "addresses"] j
  let need {α : Type} (key : String) (read : Json → Except String α) : Except String α :=
    (get key).elim (.error s!"the key '{key}' is missing") fun x => within key (read x)
  let count := "a whole number from 1 to 4294967296 is needed"
  return {
    name := ← need "name" (text fun s => if s.isEmpty then .error "name must not be empty" else .ok s)
    left := ← need "left" (text number)
    right := ← need "right" (text number)
    size := ← need "bytes" fun x => match x.getNat? with
      | .ok n => if 0 < n ∧ n ≤ 2 ^ 32 then .ok n else .error count
      | .error _ => .error count
    kind := ← need "kind" (text kind)
    addresses := ← (get "addresses").elim (.ok []) fun x => within "addresses" <|
      list (fun n => n.getNat?.mapError fun _ => "a whole number is needed") x }

/-- The value of `gp` on each side. -/
def globalPointers (j : Json) : Except String (Word × Word) := do
  let get ← object ["left", "right"] j
  let need (key : String) : Except String Word :=
    (get key).elim (.error s!"the key '{key}' is missing") fun x => within key (text number x)
  return (← need "left", ← need "right")

/-- A claim with calls, from a file of format 3. It may name variables that moved. -/
def withCalls (compressed : Bool) (dir : FilePath) (j : Json) : ExceptT String IO Variables.Claim := do
  let get ← ExceptT.mk (pure (object ["format", "processor", "function", "left", "right", "calls", "variables", "gp"] j))
  let need (key : String) : ExceptT String IO Json :=
    (get key).elim (throw s!"the key '{key}' is missing") pure
  let described ← need "function"
  let calls ← need "calls"
  let claim : Variables.Claim := {
    function := ← ExceptT.mk (pure (within "function" (function described)))
    left := ← ExceptT.adapt ("left: " ++ ·) (pieces compressed dir (← need "left"))
    right := ← ExceptT.adapt ("right: " ++ ·) (pieces compressed dir (← need "right"))
    calls := ← ExceptT.mk (pure (within "calls" (list function calls)))
    variables := ← ExceptT.mk (pure ((get "variables").elim (.ok []) fun x =>
      within "variables" (list variableEntry x)))
    gp := ← ExceptT.mk (pure ((get "gp").elim (.ok none) fun x => within "gp" (some <$> globalPointers x))) }
  ExceptT.mk (pure (movedFits compressed claim))
  return claim

/-- The first instruction of a claim with calls that only processors with the M extension have. -/
def firstMWithCalls (c : Calls.Claim) : Option String :=
  let on (side : String) (code : List Calls.Piece) : Option String :=
    code.findSome? fun p => (p.code.zipIdx.find? (·.1.needsM)).map fun (it, i) =>
      s!"instruction {i + 1} of the {side} code at 0x{p.start.toHex}, {it.toHex}"
  on "left" c.left <|> on "right" c.right

/--
The text of a claim file of format 3 for this claim, with every field and instruction written out. It names the
smallest processor that has all of the instructions and can jump to all of the addresses.
-/
def renderFormat3 (c : Calls.Claim) (more : Nat → String) (last : String) : String :=
  let quote (s : String) := (Json.str s).compress
  let list (items : List String) := "[" ++ ", ".intercalate items ++ "]"
  let address (w : Word) := quote ("0x" ++ w.toHex)
  let regs (rs : List Reg) := list (rs.map (quote <| regName ·))
  let function (f : Calls.Function) (number : Nat) : String :=
    let partName (p : Part) :=
      match (f.memory.map fun m => (⟨m.reg, m.offset, m.size, .read⟩ : Part)).idxOf? p with
      | some i => s!"part{i + 1}"
      | none => "missing-part"
    let cond (reg : Reg) (key : String) (value : Word) :=
      s!"\{\"register\": {quote (regName reg)}, {quote key}: {address value}}"
    let conds := f.assume.map fun
      | .eq reg value => cond reg "equals" value
      | .below reg value => cond reg "below" value
      | .multipleOf reg n => s!"\{\"register\": {quote (regName reg)}, \"multipleOf\": {n}}"
      | .signed reg bits => s!"\{\"register\": {quote (regName reg)}, \"signed\": {bits}}"
      | .apart a b => s!"\{\"apart\": {list [quote (partName a), quote (partName b)]}}"
    let memory := f.memory.zipIdx.map fun (p, i) =>
      let use := match p.use with | .read => "read" | .write => "write" | .fill => "fill" | .scratch => "scratch"
      s!"\{\"name\": {quote s!"part{i + 1}"}, \"at\": {quote (regName p.reg)}, \"offset\": {p.offset.toInt}, " ++
        s!"\"bytes\": {p.size}, \"access\": {quote use}}"
    s!"\{\"name\": {quote f.name}, \"left\": {address f.left}, \"right\": {address f.right}, " ++
      s!"\"arguments\": {regs f.args}, \"mayRead\": {regs f.mayRead}, \"results\": {regs f.results}, " ++
      s!"\"memory\": {list memory}, \"assume\": {list conds}, \"stack\": {f.stack}, " ++
      s!"\"returns\": {f.returns}{more number}}"
  let pieces (code : List Calls.Piece) := list <| code.map fun p =>
    s!"\{\"at\": {address p.start}, \"code\": {list (p.code.map (quote ·.toHex))}}"
  let code := c.left ++ c.right
  let addresses := code.map (·.start) ++ (c.function :: c.calls).flatMap fun f => [f.left, f.right]
  let compressed := code.any (·.code.any (·.size == 2)) || addresses.any (·.toNat % 4 != 0)
  let processor := "rv32i" ++ (if (firstMWithCalls c).isSome then "m" else "") ++ (if compressed then "c" else "")
  "{\n" ++
  "  \"format\": 3,\n" ++
  s!"  \"processor\": {quote processor},\n" ++
  s!"  \"function\": {function c.function 0},\n" ++
  s!"  \"left\": {pieces c.left},\n" ++
  s!"  \"right\": {pieces c.right},\n" ++
  s!"  \"calls\": {list (c.calls.zipIdx.map fun (f, i) => function f (i + 1))}{last}\n" ++
  "}\n"

/-- The text of a claim file of format 3 for this claim. -/
def renderCalls (c : Calls.Claim) : String :=
  renderFormat3 c (fun _ => "") ""

def kindName : Variables.Kind → String
  | .data => "data"
  | .constant => "constant"
  | .code => "code"

/-- The text of a claim file of format 3 for this claim about moved variables. Empty fields are left out. -/
def renderVariables (c : Variables.Claim) : String :=
  let one (x : Variables.Variable) : String :=
    s!"\{\"name\": {(Json.str x.name).compress}, \"left\": \"0x{x.left.toHex}\", \"right\": \"0x{x.right.toHex}\", " ++
      s!"\"bytes\": {x.size}, \"kind\": \"{kindName x.kind}\", \"addresses\": {x.addresses}}"
  let registers (key : String) (rs : List Reg) : String :=
    if rs.isEmpty then ""
    else s!", \"{key}\": [{", ".intercalate (rs.map fun r => s!"\"{regName r}\"")}]"
  let addresses (number : Nat) : String :=
    ((c.function :: c.calls)[number]?).elim "" fun f =>
      registers "addressArgs" f.addressArgs ++ registers "addressResults" f.addressResults
  let variables := if c.variables.isEmpty then ""
    else s!",\n  \"variables\": [{", ".intercalate (c.variables.map one)}]"
  let gp := c.gp.elim "" fun (left, right) =>
    s!",\n  \"gp\": \{\"left\": \"0x{left.toHex}\", \"right\": \"0x{right.toHex}\"}"
  renderFormat3 (unmoved c) addresses (variables ++ gp)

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

/-- A claim as a file gives it. -/
structure Loaded where
  claim : Challenge.AnyClaim
  /--
  Why there must not be a verdict: the processor that the file names does not have all of the instructions.
  The model has them, so a proof of the claim says nothing about that processor.
  -/
  refused : Option String := none

/--
What a file asks: a claim about two pieces of code, or one with calls. They are kept apart, so that a claim with
calls is never taken for one without them.
-/
inductive Asked
  | plain (loaded : Loaded)
  | calls (claim : Calls.Claim) (refused : Option String)
  /-- a claim with calls that says something about variables that moved -/
  | variables (claim : Variables.Claim) (refused : Option String)

/--
Reads any kind of claim, checking the format and processor before processor-specific keys. The
file is read only once, because a pipe gives its text only once.
-/
def load (path : FilePath) : IO Asked := do
  let source ← IO.FS.readFile path
  let get {α : Type} (x : Except String α) : IO α := IO.ofExcept (within path.toString x)
  let j ← get (within "this is not valid JSON" (Json.parse source))
  let format ← match j.getObjVal? "format" with
  | .ok 1 => pure 1
  | .ok 2 => pure 2
  | .ok 3 => pure 3
  | .ok other => throw <| IO.userError s!"{path}: format {other.compress} is not supported, only formats 1, 2 and 3"
  | .error _ => throw <| IO.userError s!"{path}: the key 'format' is missing"
  let processor ← get (j.getObjVal? "processor" |>.mapError fun _ => "the key 'processor' is missing")
  let dir := path.parent.getD "."
  match processor with
  | .str "rv32i" | .str "rv32im" | .str "rv32ic" | .str "rv32imc" =>
    if (j.getObjVal? "align").isOk then
      throw <| IO.userError s!"{path}: the key 'align' is only for armv6-m claims"
    let multiplies := processor == .str "rv32im" || processor == .str "rv32imc"
    let compressed := processor == .str "rv32ic" || processor == .str "rv32imc"
    let lacks (place : String) : String :=
      let (this, other) := if compressed then ("rv32ic", "rv32imc") else ("rv32i", "rv32im")
      s!"{this} processors do not have {place}; for a processor that has it, the claim has to say \"{other}\""
    if format == 3 then
      let claim ← get (← (withCalls compressed dir j).run)
      let refused := if multiplies then none else (firstMWithCalls (unmoved claim)).map lacks
      return if moved claim then .variables claim refused else .calls (unmoved claim) refused
    let p ← get (parts j format)
    let known ← p.holds.mapM fun (name, part, j) => do
      get (within s!"memory: part '{name}': holds" (← holds dir part j))
    let claim : Claim := {
      left := ← get (within "left" (← rv32Code compressed dir p.left))
      right := ← get (within "right" (← rv32Code compressed dir p.right))
      assume := p.assume
      mayDiffer := p.mayDiffer
      memory := p.memory
      known }
    let refused := if multiplies then none else (firstM claim).map lacks
    return .plain { claim := .rv32 claim, refused }
  | .str "armv6-m" =>
    if format != 1 then throw <| IO.userError s!"{path}: format {format} is not supported for armv6-m"
    let fields ← get (object ["format", "processor", "left", "right", "assume", "mayDiffer", "compareFlags",
      "align"] j)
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
    -- `"align": 4` says that both pieces of code start at a multiple of four
    let align ← get <| (fields "align").elim (.ok false) fun x => within "align" do
      match x.getNat? with
      | .ok 4 => pure true
      | _ => throw "the only value is the number 4, for code that starts at a multiple of four"
    return .plain { claim := .armv6m {
      left := ← get (within "left" (← code halfword halfwords dir left))
      right := ← get (within "right" (← code halfword halfwords dir right))
      assume, mayDiffer := mayDiffer.flatten, compareFlags, align } }
  | other => throw <| IO.userError <| s!"{path}: processor {other.compress} is not supported, only \"rv32i\", " ++
    "\"rv32im\", \"rv32ic\", \"rv32imc\" or \"armv6-m\""

/--
Reads a claim that a verdict can be about: with or without calls. There is no such claim about moved variables.
-/
def loadAny (path : FilePath) : IO Loaded := do
  match ← load path with
  | .plain loaded => return loaded
  | .calls claim refused => return { claim := .calls claim, refused }
  | .variables .. => throw <| IO.userError s!"{path}: there are no verdicts about claims with variables that moved"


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
  s!"  \"compareFlags\": {c.compareFlags}" ++ (if c.align then ",\n  \"align\": 4\n" else "\n") ++
  "}\n"

def renderAny : Challenge.AnyClaim → String
  | .rv32 c => render c
  | .armv6m c => renderArm c
  | .calls c => renderCalls c

end Matchmark.ClaimFile
