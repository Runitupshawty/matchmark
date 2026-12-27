import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Plan
import Matchmark.Prove.Sat.Solve
import Matchmark.Trusted.ClaimFile

open Matchmark Matchmark.Prove

def main (args : List String) : IO UInt32 := do
  let [file, output] := args | IO.eprintln "usage: clauses.lean CLAIM.json OUT.cnf"; return 1
  let loaded ← ClaimFile.loadAny file
  if loaded.refused.isSome then IO.println "no solver question"; return 1
  let .rv32 c := loaded.claim | IO.println "no solver question"; return 1
  let some start := Input.meeting c.assume | IO.println "no solver question"; return 1
  let .ok (left, right) := Sat.plans c [start] | IO.println "no solver question"; return 1
  let some p := Sat.problem c left right | IO.println "no solver question"; return 1
  let cnf := p.cnf
  if cnf.clauses.any (·.isEmpty) then IO.println "no solver question"; return 1
  IO.FS.writeFile output cnf.dimacs
  return 0
