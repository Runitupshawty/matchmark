/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Elf
import Matchmark.Certificate

/-! Compares functions in ELF files; no verdict rests on this list. -/
set_option autoImplicit false
namespace Matchmark.Builds

/-- What the list says about the functions with one name. -/
inductive State
  | onlyOld
  | onlyNew
  /-- The same instructions, with no dependency outside the function except data. -/
  | same
  /-- Equal instructions whose meaning may depend on where the function lies. -/
  | uncovered (reason : String)
  | changed
  | duplicate
  | unreadable (reason : String)
  deriving BEq, Repr

/-- Finds the first instruction that is unsupported or leaves the function. -/
def leaves (code : List RV32.Encoded) : Option String := Id.run do
  for (instruction, index) in code.zipIdx do
    let text := s!"instruction {index + 1}, {instruction.toHex}"
    match instruction.decode with
    | none => return some s!"the model does not cover {text}"
    | some (.branch _ _ _ offset) | some (.jump offset) =>
      if (RV32.target code index offset).isNone then return some s!"{text}, leads out of the function"
    | some _ => pure ()
  match code.getLast? with
  | some i =>
    match i.decode with
    | some .ret | some (.jump _) => return none
    | _ => return some "the code runs on past its last instruction"
  | none => return some "the code runs on past its last instruction"

/-- Groups symbols under their names. -/
private def byName (symbols : Array Elf.Symbol) : Std.HashMap String (Array Elf.Symbol) := Id.run do
  let mut result := {}
  for symbol in symbols do
    result := result.insert symbol.name ((result[symbol.name]?.getD #[]).push symbol)
  return result

/-- Compares each function name from two files. -/
def functions (old new : Elf.File) : Elf.Parse (List (String × State)) := do
  let left ← old.symbols 2
  let right ← new.symbols 2
  if left.isEmpty || right.isEmpty then throw "no function symbols; the program may be stripped"
  let lm := byName left
  let rm := byName right
  let names := ((lm.toList.map Prod.fst) ++
    (rm.toList.filter (fun (name, _) => !lm.contains name)).map Prod.fst).mergeSort (· ≤ ·)
  names.mapM fun name => do
    let ls := lm[name]?.getD #[]
    let rs := rm[name]?.getD #[]
    let state : State := if ls.size > 1 || rs.size > 1 then .duplicate
      else if ls.isEmpty then .onlyNew
      else if rs.isEmpty then .onlyOld
      else match ls[0]?, rs[0]? with
        | some l, some r => match old.code l with
          | .error e => .unreadable s!"old: {e}"
          | .ok a => match new.code r with
            | .error e => .unreadable s!"new: {e}"
            | .ok b => if a != b then .changed
              else match leaves a with
                | some reason => .uncovered reason
                | none => .same
        | _, _ => .unreadable "missing symbol"
    return (name, state)

/-- A loaded section, including its location, permissions and file contents. -/
private structure DataSection where
  name : String
  flags : Nat
  address : Nat
  size : Nat
  bytes : Array UInt8
  deriving BEq, Repr

/-- A defined variable and the section containing it. -/
private structure Variable where
  name : String
  «section» : String
  address : Nat
  size : Nat
  deriving BEq, Repr

/-- Reads loaded data sections, refusing bytes that still need relocation. -/
private def dataSections (f : Elf.File) : Elf.Parse (Except String (List DataSection)) := do
  let mut result := []
  for (s, idx) in f.sections.toList.zipIdx do
    if s.flags / 2 % 2 == 1 && s.flags / 4 % 2 == 0 && s.size > 0 then
      let name ← f.sectionName s
      if !f.linked && f.sections.any (fun r => (r.kind == 4 || r.kind == 9) && r.info == idx) then
        return .error s!"the linker still changes {name}"
      let bytes ← if s.kind == 8 then pure ByteArray.empty else do
        Elf.bounded f.bytes s.offset s.size
        pure (f.bytes.extract s.offset (s.offset + s.size))
      result := ⟨name, s.flags, s.addr, s.size, bytes.data⟩ :: result
  return .ok result

/--
Reads the loaded code sections, and says if one of them has a byte other than zero that belongs to no
function symbol: code that no line of the list is about. Refuses such code if the linker still changes it.
-/
private def codeSections (f : Elf.File) : Elf.Parse (Except String (List DataSection × Bool)) := do
  let symbols ← f.symbols 2
  let mut result := []
  let mut other := false
  for (s, idx) in f.sections.toList.zipIdx do
    if s.flags / 2 % 2 == 1 && s.flags / 4 % 2 == 1 && s.size > 0 then
      let name ← f.sectionName s
      let bytes ← if s.kind == 8 then pure #[] else do
        Elf.bounded f.bytes s.offset s.size
        pure (f.bytes.extract s.offset (s.offset + s.size)).data
      let base := if f.linked then s.addr else 0
      let mut inside := Array.replicate bytes.size false
      for symbol in symbols do
        if symbol.«section» == idx && symbol.address ≥ base then
          let start := symbol.address - base
          for i in [start:min (start + symbol.size) bytes.size] do
            inside := inside.set! i true
      if (bytes.zip inside).any (fun (byte, covered) => byte != 0 && !covered) then other := true
      unless f.linked do
        for r in f.sections do
          if (r.kind == 4 || r.kind == 9) && r.info == idx then
            unless r.entry ≥ 8 && r.size % r.entry == 0 do throw "invalid relocation table"
            for j in [0:r.size / r.entry] do
              unless inside[← Elf.number f.bytes (r.offset + j * r.entry) 4]?.getD false do
                return .error s!"the linker still changes {name}"
      result := ⟨name, s.flags, s.addr, s.size, bytes⟩ :: result
  return .ok (result, other)

/-- The names under which two files do not have the same sections. -/
private def changedSections (a b : List DataSection) : List String :=
  let names := ((a ++ b).map (·.name)).eraseDups.mergeSort (· ≤ ·)
  names.filter fun name =>
    let sort (xs : List DataSection) := xs.mergeSort (fun x y => reprStr x ≤ reprStr y)
    sort (a.filter (·.name == name)) != sort (b.filter (·.name == name))

/-- Says what differs outside the functions and the data: other code and the entry address. -/
def outside (old new : Elf.File) : Elf.Parse (List String) := do
  let code := match ← codeSections old, ← codeSections new with
    | .ok (a, inOld), .ok (b, inNew) =>
      let names := changedSections a b
      if !(inOld || inNew) || names.isEmpty then []
      else ["there is code outside the functions, and these sections differ: " ++
        String.intercalate ", " names]
    | .error e, _ | _, .error e => ["code outside the functions not compared: " ++ e]
  -- the entry address is at byte 24 of the header
  let entry := if (← Elf.number old.bytes 24 4) == (← Elf.number new.bytes 24 4) then []
    else ["entry address differs"]
  return code ++ entry

/-- Reads defined variables with the names of their sections. -/
private def variables (f : Elf.File) : Elf.Parse (List Variable) := do
  let mut result := []
  for s in (← f.symbols 1) do
    let name ← if s.«section» ≥ 0xff00 then pure (toString s.«section») else do
      let some sec := f.sections[s.«section»]? | throw "invalid variable section"
      f.sectionName sec
    result := ⟨s.name, name, s.address, s.size⟩ :: result
  return result

/-- Lists changed data section names and records changed variables. -/
def data (old new : Elf.File) : Elf.Parse (Except String (List String)) := do
  let left ← dataSections old
  let right ← dataSections new
  let (.ok a, .ok b) := (left, right) | return .error <| match left, right with
    | .error e, _ => e
    | _, .error e => e
    | _, _ => "data cannot be compared"
  let changed := changedSections a b
  let x ← variables old
  let y ← variables new
  let sortVars (xs : List Variable) := xs.mergeSort (fun x y => reprStr x ≤ reprStr y)
  return .ok (if sortVars x == sortVars y then changed else changed ++ ["variables"])

/-- A comparison of function instructions, loaded data and what lies outside both. -/
structure Comparison where
  functions : List (String × State)
  data : Except String (List String)
  /-- One line for each difference outside the functions and the data. -/
  outside : List String

/-- Compares the functions, the data and the rest of two ELF files. -/
def compare (old new : ByteArray) : Elf.Parse Comparison := do
  let a ← Elf.File.read old
  let b ← Elf.File.read new
  return ⟨← functions a b, ← data a b, ← outside a b⟩

/-- Returns zero only for identical covered functions, identical data and no difference outside them. -/
def Comparison.code (c : Comparison) : UInt32 :=
  if c.functions.all (fun (_, state) => state == .same) &&
      (match c.data with | .ok [] => true | _ => false) && c.outside.isEmpty then 0 else 2

/--
Names come from the files. A character that could start a new line, move the cursor or reorder the text
is written as `?`, so that a name cannot pose as a line of the list.
-/
private def printable (line : String) : String :=
  line.map fun c =>
    let n := c.val
    if n < 32 || (127 ≤ n && n < 160) || (0x2028 ≤ n && n ≤ 0x202e) || (0x2066 ≤ n && n ≤ 0x2069) then '?'
    else c

/-- Formats one function in the listing. -/
def functionLine (name : String) (state : State) : String :=
  let (label, detail) := match state with
    | .onlyOld => ("only in old", "")
    | .onlyNew => ("only in new", "")
    | .same => ("same code", "")
    | .uncovered reason => ("same words but not covered", s!": {reason}")
    | .changed => ("changed", "")
    | .duplicate => ("duplicate", "")
    | .unreadable reason => ("unreadable", s!": {reason}")
  let padding := String.ofList (List.replicate (28 - label.length) ' ')
  printable (label ++ padding ++ name ++ detail)

/-- Gives each function a distinct portable claim filename. -/
def fileNames (names : List String) : List String := Id.run do
  let mut used : List String := []
  let mut result := []
  for name in names do
    let chars := name.toList.take 100 |>.map fun c =>
      if c.isAlphanum && c.toNat < 128 || c == '_' || c == '-' || c == '.' then c else '_'
    let chars := match chars with
      | '.' :: rest => '_' :: rest
      | [] => ['_']
      | _ => chars
    let mut base := String.ofList chars
    let device := (base.splitOn ".").head!.toLower
    if ["con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7",
        "com8", "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8",
        "lpt9"].contains device then base := "_" ++ base
    let mut candidate := base ++ ".json"
    for i in [2:names.length + 3] do
      if used.contains candidate.toLower then candidate := base ++ "-" ++ toString i ++ ".json"
    used := candidate.toLower :: used
    result := candidate :: result
  return result.reverse

/-- The answer for a changed function. -/
inductive Answer
  | equivalent | different | unknown | error | noClaim
  deriving BEq, Repr

/-- Combines answers with the parts of a comparison that have no answer. -/
def exitCode (c : Comparison) (answers : List (String × Answer)) : UInt32 :=
  if answers.any (fun (_, a) => a == .different) then 1
  else if answers.any (fun (_, a) => a == .error) then 3
  else if c.functions.all (fun (name, state) => state == .same ||
      (state == .changed && answers.any (fun (n, a) => n == name && a == .equivalent))) &&
      (match c.data with | .ok [] => true | _ => false) && c.outside.isEmpty then 0 else 2

/-- Formats a comparison for a person. -/
def Comparison.text (c : Comparison) : String := Id.run do
  let lines := c.functions.map fun (name, state) => functionLine name state
  let dataLine := match c.data with
    | .ok [] => "data is the same"
    | .ok names => "data differs: " ++ String.intercalate ", " names
    | .error reason => "data not compared: " ++ reason
  return String.intercalate "\n" ((lines ++ [dataLine] ++ c.outside).map printable) ++ "\n"

/-- Compares two files; an error about a file that cannot be read names it. -/
private def load (old new : System.FilePath) : IO Comparison := do
  let read (path : System.FilePath) := do
    let bytes ← IO.FS.readBinFile path
    let file ← IO.ofExcept <| (Elf.File.read bytes).mapError fun e => IO.userError s!"{path}: {e}"
    return file
  let a ← read old
  let b ← read new
  let fs ← IO.ofExcept <| functions a b |>.mapError IO.userError
  let ds ← IO.ofExcept <| data a b |>.mapError IO.userError
  let rest ← IO.ofExcept <| outside a b |>.mapError IO.userError
  return ⟨fs, ds, rest⟩

/-- Reads two files and returns their comparison text and exit code. -/
def list (old new : System.FilePath) : IO (String × UInt32) := do
  let c ← load old new
  return (c.text, c.code)

/-- Creates a file only if it does not exist. -/
private def writeNew (path : System.FilePath) (contents : String) : IO Unit := do
  let handle ← IO.FS.Handle.mk path .writeNew
  handle.putStr contents
  handle.flush

/-- Writes claims and reports each answer in function order. -/
def answer (old new dir : System.FilePath) (ask : System.FilePath → IO (String × List String))
    (say : String → IO Unit) : IO UInt32 := do
  let c ← load old new
  try
    Certificate.checkFree dir
    IO.FS.createDirAll dir
    let probe := dir / ".matchmark-write-test"
    writeNew probe ""
    IO.FS.removeFile probe
  catch e => throw <| IO.userError s!"{dir}: {e}"
  let files := fileNames (c.functions.map Prod.fst)
  let mut answers := []
  for ((name, state), file) in c.functions.zip files do
    if state != .changed then
      say (functionLine name state)
    else
      let claim ← (Elf.claim old new name).toBaseIO
      match claim with
      | .error e =>
        let label := "changed, no claim"
        say <| printable <| label ++ String.ofList (List.replicate (28 - label.length) ' ') ++
          name ++ ": " ++ e.toString
        answers := (name, .noClaim) :: answers
      | .ok contents =>
        let path := dir / file
        try writeNew path contents
        catch e => throw <| IO.userError s!"{dir}: {e}"
        let (word, details) ← ask path
        let result := match word with
          | "equivalent" => Answer.equivalent
          | "different" => Answer.different
          | "unknown" => Answer.unknown
          | _ => Answer.error
        let label := "changed, " ++ word
        say <| printable <| label ++ String.ofList (List.replicate (28 - label.length) ' ') ++
          name ++ "  (" ++ path.toString ++ ")"
        if result != .equivalent then
          for detail in details do
            for line in detail.splitOn "\n" do say ("    " ++ line)
        answers := (name, result) :: answers
  let rest := (c.text.splitOn "\n").drop c.functions.length
  for line in rest.dropLast do say line
  return exitCode c answers

end Matchmark.Builds
