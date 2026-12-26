/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean

/-!
# Audit of the compiled library

Goes through everything that was compiled from the folder `Matchmark/` and complains about

- axioms besides Lean's three standard ones. `sorry` and `native_decide` count as axioms too.
- code in `Trusted/` that does not have to do what it says, or that proofs cannot look into:
  `unsafe`, `partial`, `opaque`, `implemented_by`, `extern` and `csimp`.
- files in `Trusted/` that import anything but Lean and `Trusted/`.

    lake env lean --run tools/audit.lean Matchmark
-/

open Lean System

def standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- The ways in which a definition can behave differently from what the proofs say about it. -/
def tricks (env : Environment) (info : ConstantInfo) : List String :=
  [("unsafe", info.isUnsafe),
   ("partial or opaque", info.isPartial || info matches .opaqueInfo _),
   ("implemented_by", (Compiler.getImplementedBy? env info.name).isSome),
   ("extern", (getExternAttrData? env info.name).isSome),
   ("csimp", Compiler.hasCSimpAttribute env info.name)].filterMap fun (trick, used) =>
    if used then some trick else none

/-- Whether Lean made this definition by itself. It uses such tricks for a few helpers. -/
def isHelper (info : ConstantInfo) : CoreM Bool := do
  let .str _ last := info.name | return false
  return ["ctorIdx", "_impl", "_unsafe_rec"].contains last &&
    (← findDeclarationRanges? info.name).isNone

/-- What is wrong with one compiled file. -/
def problems (root module : Name) (data : ModuleData) : CoreM (Array String) := do
  let trusted := (root ++ `Trusted).isPrefixOf module
  let mut found := #[]
  if trusted then
    for i in data.imports do
      unless [`Init, `Std, `Lean, root ++ `Trusted].any (·.isPrefixOf i.module) do
        found := found.push s!"imports {i.module}"
  for info in data.constants do
    for used in ← collectAxioms info.name do
      unless standardAxioms.contains used do
        found := found.push s!"{privateToUserName info.name} uses the axiom {used}"
    if trusted && !(← isHelper info) then
      for trick in tricks (← getEnv) info do
        found := found.push s!"{privateToUserName info.name} is {trick}"
  return found.map fun problem => s!"{module}: {problem}"

unsafe def main (args : List String) : IO UInt32 := do
  let [folder] := args | throw <| IO.userError "usage: audit.lean FOLDER"
  let root := folder.toName
  let files := (← FilePath.walkDir folder).filter (·.extension == some "lean")
  let modules := files.map fun file => (file.withExtension "").components.foldl .str .anonymous
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((modules.push root).map ({ module := · })) {} (loadExts := true)
  let mut found := #[]
  let mut count := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf module then
      let (more, _) ← (problems root module data).toIO { fileName := "", fileMap := default } { env }
      found := found ++ more
      count := count + data.constants.size
  found.forM fun problem => IO.eprintln problem
  IO.println s!"{modules.size + 1} files with {count} definitions, {found.size} problems"
  return if found.isEmpty then 0 else 1
