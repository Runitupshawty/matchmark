/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Plan
import Matchmark.Prove.Sat.Solve
import Matchmark.Trusted.ClaimFile

/-! Writes a RISC-V claim's first search plan as DIMACS clauses.
Run `lake env lean --run tools/clauses.lean CLAIM.json OUT.cnf`.
-/

open Matchmark Matchmark.Prove

def main (args : List String) : IO UInt32 := do
  let [file, output] := args | IO.eprintln "usage: clauses.lean CLAIM.json OUT.cnf"; return 1
  let loaded ← ClaimFile.loadAny file
  if loaded.refused.isSome then IO.println "no solver question"; return 1
  let .rv32 c := loaded.claim | IO.println "no solver question"; return 1
  let .ok start := Input.meeting c.assume | IO.println "no solver question"; return 1
  let .ok plans := Sat.plans c [start] | IO.println "no solver question"; return 1
  let some p := Sat.problem c plans.cells plans.left plans.right | IO.println "no solver question"; return 1
  let cnf := p.cnf
  if cnf.clauses.any (·.isEmpty) then IO.println "no solver question"; return 1
  let mapping := String.join <| (cnf.bits.toList.zipIdx).map fun (bit, i) =>
    s!"c variable {i + 1}: row {bit / 32}, bit {bit % 32}\n"
  IO.FS.writeFile output (mapping ++ cnf.dimacs)
  return 0
