/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Elf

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

/-- A loaded data section, including its location and file contents. -/
private structure DataSection where
  name : String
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
      result := ⟨name, s.addr, s.size, bytes.data⟩ :: result
  return .ok result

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
  let names := ((a ++ b).map (·.name)).eraseDups.mergeSort (· ≤ ·)
  let changed := names.filter fun name =>
    let sort (xs : List DataSection) := xs.mergeSort (fun x y => reprStr x ≤ reprStr y)
    sort (a.filter (·.name == name)) != sort (b.filter (·.name == name))
  let x ← variables old
  let y ← variables new
  let sortVars (xs : List Variable) := xs.mergeSort (fun x y => reprStr x ≤ reprStr y)
  return .ok (if sortVars x == sortVars y then changed else changed ++ ["variables"])

/-- A comparison of function instructions and loaded data. -/
structure Comparison where
  functions : List (String × State)
  data : Except String (List String)

/-- Compares the functions and data of two ELF files. -/
def compare (old new : ByteArray) : Elf.Parse Comparison := do
  let a ← Elf.File.read old
  let b ← Elf.File.read new
  return ⟨← functions a b, ← data a b⟩

/-- Returns zero only for identical covered functions and identical data. -/
def Comparison.code (c : Comparison) : UInt32 :=
  if c.functions.all (fun (_, state) => state == .same) &&
      (match c.data with | .ok [] => true | _ => false) then 0 else 2

/-- Formats a comparison for a person. -/
def Comparison.text (c : Comparison) : String := Id.run do
  let mut lines := []
  for (name, state) in c.functions do
    let (label, detail) := match state with
      | .onlyOld => ("only in old", "")
      | .onlyNew => ("only in new", "")
      | .same => ("same code", "")
      | .uncovered reason => ("same words but not covered", s!": {reason}")
      | .changed => ("changed", "")
      | .duplicate => ("duplicate", "")
      | .unreadable reason => ("unreadable", s!": {reason}")
    let padding := String.ofList (List.replicate (28 - label.length) ' ')
    lines := lines ++ [label ++ padding ++ name ++ detail]
  let dataLine := match c.data with
    | .ok [] => "data is the same"
    | .ok names => "data differs: " ++ String.intercalate ", " names
    | .error reason => "data not compared: " ++ reason
  return String.intercalate "\n" (lines ++ [dataLine]) ++ "\n"

/-- Reads two files and returns their comparison text and exit code. -/
def list (old new : System.FilePath) : IO (String × UInt32) := do
  let read (path : System.FilePath) := do
    let bytes ← IO.FS.readBinFile path
    let file ← IO.ofExcept <| (Elf.File.read bytes).mapError fun e => IO.userError s!"{path}: {e}"
    return file
  let a ← read old
  let b ← read new
  let fs ← IO.ofExcept <| functions a b |>.mapError IO.userError
  let ds ← IO.ofExcept <| data a b |>.mapError IO.userError
  let c : Comparison := ⟨fs, ds⟩
  return (c.text, c.code)

end Matchmark.Builds
