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

end Matchmark.Builds
