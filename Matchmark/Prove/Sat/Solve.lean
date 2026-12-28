/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Check
import Matchmark.Trusted.Project
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Asking a SAT solver

The solver gets the clauses of a `Problem`. If it finds values that make them all true, those show
an input on which the two pieces of code differ. If there are none, it writes down how it found
out, and this file turns that into resolution steps for `load_steps`.

Nothing here is trusted: if a step is wrong, Lean's kernel does not accept the proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32
open Std (HashMap HashSet)
open System (FilePath)

/--
Clauses as the solver wants them. It has its own numbers for the bits that are not known: literal
`2 * n` says that bit number `n` is one, and `2 * n + 1` that it is zero.
-/
structure Cnf where
  clauses : Array (Array Nat) := #[]
  /-- the family of each clause, and its number there -/
  origin : Array (Nat × Nat) := #[]
  /-- what the bits are: `32 * row + bit` -/
  bits : Array Nat := #[]

/-- The values of the bits that are known, by `32 * row + bit`. -/
def Problem.knownBits (p : Problem) : HashMap Nat Bool := Id.run do
  let mut known := {}
  for k in p.known do
    for bit in [0:32] do
      if k.zeros.getLsbD bit then known := known.insert (32 * k.row + bit) false
      if k.ones.getLsbD bit then known := known.insert (32 * k.row + bit) true
  return known

/-- The clauses without those that are true anyway, and without literals known to be false. -/
def Problem.cnf (p : Problem) : Cnf := Id.run do
  let known := p.knownBits
  let mut numbers : HashMap Nat Nat := {}
  let mut cnf : Cnf := {}
  let mut family := 0
  for f in p.families do
    for i in [0:f.count] do
      let lits := f.fixed.map (fun l => (32 * l.row + l.bit, l.value)) ++
        f.moving.map fun l => (32 * l.row + l.bit + i, l.value)
      if lits.any fun (bit, value) => known[bit]? = some value || lits.contains (bit, !value) then
        continue
      let mut clause := #[]
      for (bit, value) in lits.eraseDups do
        if known.contains bit then continue
        unless numbers.contains bit do
          numbers := numbers.insert bit cnf.bits.size
          cnf := { cnf with bits := cnf.bits.push bit }
        clause := clause.push (2 * numbers.getD bit 0 + if value then 0 else 1)
      cnf := { cnf with
        clauses := cnf.clauses.push clause
        origin := cnf.origin.push (family, i) }
    family := family + 1
  return cnf

/-- The file for the solver, in the usual DIMACS format. -/
def Cnf.dimacs (cnf : Cnf) : String := Id.run do
  let mut text := s!"p cnf {cnf.bits.size} {cnf.clauses.size}\n"
  for clause in cnf.clauses do
    for l in clause do
      text := text ++ (if l % 2 = 0 then "" else "-") ++ toString (l / 2 + 1) ++ " "
    text := text ++ "0\n"
  return text

/-- How a clause follows from others by resolution. -/
structure Derivation where
  /-- the clause to start with -/
  first : Nat
  /-- the clauses to resolve with, each with the literal in it that is resolved away -/
  rest : Array (Nat × Nat) := #[]

/--
Turns one step of the solver into resolution. The solver only names clauses, the `hints`. If all
literals of the new clause are false, then each hint in turn has just one literal left that can be
true, until one has none. Resolving that last hint with the ones before it, backwards, gives the
new clause, or one with fewer literals.

`mark` has an entry for each literal, all `false` when this starts and when it ends.
-/
def derive (clauses : HashMap Nat (Array Nat)) (mark : Array Bool) (clause hints : Array Nat) :
    Option (Derivation × Array Nat) × Array Bool := Id.run do
  let opposite (l : Nat) := l ^^^ 1
  let mut mark := mark
  -- first, `mark` says which literals are false
  let mut marked := clause
  for l in clause do mark := mark.set! l true
  let mut used : Array (Nat × Nat) := #[]
  let mut last := none
  for hint in hints do
    let left := (clauses.getD hint #[]).filter fun l => !mark[l]!
    if h : left.size = 0 then
      last := some hint
      break
    else if left.size = 1 && !mark[opposite left[0]]! then
      used := used.push (hint, left[0])
      marked := marked.push (opposite left[0])
      mark := mark.set! (opposite left[0]) true
  for l in marked do mark := mark.set! l false
  let some first := last | return (none, mark)
  -- from here on, `mark` says which literals are in the clause so far
  marked := clauses.getD first #[]
  for l in marked do mark := mark.set! l true
  let mut rest := #[]
  for (hint, l) in used.reverse do
    if mark[opposite l]! then
      rest := rest.push (hint, l)
      mark := mark.set! (opposite l) false
      for other in clauses.getD hint #[] do
        if other != l && !mark[other]! then
          marked := marked.push other
          mark := mark.set! other true
  let mut result := #[]
  for l in marked do
    if mark[l]! then
      result := result.push l
      mark := mark.set! l false
  return (some ({ first, rest }, result), mark)

/-- The derivations that lead to the empty clause, in order, by the solver's clause numbers. -/
def derivations (cnf : Cnf) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) :
    Option (Array (Nat × Derivation)) := do
  let literal (l : Int) : Nat := 2 * (l.natAbs - 1) + if l < 0 then 1 else 0
  let mut clauses : HashMap Nat (Array Nat) := {}
  for (clause, i) in cnf.clauses.zipIdx do clauses := clauses.insert (i + 1) clause
  let mut mark := Array.replicate (2 * cnf.bits.size) false
  let mut all := #[]
  let mut done := false
  for step in proof do
    let (number, clause, hints) ← match step with
      | .addEmpty number hints => pure (number, #[], hints)
      | .addRup number clause hints => pure (number, clause.map literal, hints)
      | .del _ => continue
      | .addRat .. => none
    let (derived, mark') := derive clauses mark clause hints
    mark := mark'
    let (derivation, result) ← derived
    clauses := clauses.insert number result
    all := all.push (number, derivation)
    if result.isEmpty then
      done := true
      break
  guard done
  -- leave out what the last one does not need
  let mut needed : HashSet Nat := {}
  let mut kept := #[]
  for (number, d) in all.reverse do
    if kept.isEmpty || needed.contains number then
      kept := kept.push (number, d)
      needed := (needed.insert d.first).insertMany (d.rest.map (·.1))
  return kept.reverse

/-- Lean's kernel nests its work once for each clause in a derivation, so long ones are cut. -/
def longest : Nat := 24

/--
Writes the derivations down for `load_steps`. Each line is a step: the clause to start with, and
then the clauses to resolve with, each followed by the literal that is resolved away. A clause is
`b f i`, number `i` of family `f`, or `d k`, what line number `k` came to.
-/
def Cnf.steps (cnf : Cnf) (derivations : Array (Nat × Derivation)) : String := Id.run do
  let mut lines : HashMap Nat Nat := {}
  let mut text := ""
  let mut count := 0
  for (number, d) in derivations do
    let name (clause : Nat) : String :=
      if h : clause - 1 < cnf.origin.size then
        let (family, i) := cnf.origin[clause - 1]
        s!"b {family} {i}"
      else s!"d {lines.getD clause 0}"
    let write (first : String) (rest : Array (Nat × Nat)) : String :=
      rest.foldl (init := first) fun text (clause, l) =>
        let bit := cnf.bits.getD (l / 2) 0
        s!"{text} {name clause} {64 * (bit / 32) + bit % 32 + 32 * (l % 2)}"
    let mut first := name d.first
    let mut rest := d.rest
    while rest.size ≥ longest do
      count := count + 1
      text := text ++ write first (rest.extract 0 (longest - 1)) ++ "\n"
      first := s!"d {count}"
      rest := rest.extract (longest - 1) rest.size
    count := count + 1
    text := text ++ write first rest ++ "\n"
    -- not before `write` has done its work: as long as it holds `lines`, this copies the whole table
    lines := lines.insert number count
  return text

/-- What the solver found. -/
inductive Answer
  /-- the clauses contradict each other, by the steps in this text -/
  | contradiction (steps : String)
  /-- the first rows, with values that make all clauses true -/
  | input (rows : List Word)
  | failed (reason : String)

/-- The first `count` rows from the solver's lines, such as `v 1 -2 3 0`. -/
def Problem.input (p : Problem) (cnf : Cnf) (count : Nat) (out : String) : List Word := Id.run do
  let mut values := p.knownBits
  for line in out.splitOn "\n" do
    if line.startsWith "v " then
      for word in (line.drop 2).toString.splitOn " " do
        if let some n := word.trimAscii.toString.toNat? then
          if n > 0 then values := values.insert (cnf.bits.getD (n - 1) 0) true
  return (List.range count).map fun row =>
    (List.range 32).foldl (init := 0#32) fun word bit =>
      if values.getD (32 * row + bit) false then word ||| (1#32 <<< bit) else word

/--
What the solver is told so that its proofs get short, because checking them takes far longer than
finding them. It does not spend steps on making the clauses it learns shorter, and it starts with the
bits that were numbered last, those next to the results. On the pairs of functions in
`benchmarks/arithmetic` this leaves 43 of 100 resolutions, and the solver is as fast as before.
-/
def options : Array String := #["--minimize=0", "--shrink=0", "--reverse=1"]

/--
Asks the solver, for `seconds` at most. It leaves its files in `dir`. An input is what the first `count` rows
hold: the registers, and behind them the cells of memory.
-/
def solve (dir solver : FilePath) (p : Problem) (seconds : Nat) (count : Nat := 32) : IO Answer := do
  let cnf := p.cnf
  if let some i := cnf.clauses.findIdx? (·.isEmpty) then
    -- a contradiction right away, which is no question for the solver
    return .contradiction (cnf.steps #[(0, { first := i + 1 })])
  IO.FS.writeFile (dir / "problem.cnf") cnf.dimacs
  let some answer ← Project.run dir solver.toString
      (#["-q", "--lrat"] ++ options ++ #["problem.cnf", "problem.lrat"]) seconds
    | return .failed s!"The SAT solver found no answer in {seconds} seconds."
  match answer.code with
  | 10 => return .input (p.input cnf count answer.out)
  | 20 =>
    let proof ← Std.Tactic.BVDecide.LRAT.loadLRATProof (dir / "problem.lrat")
    match derivations cnf proof with
    | some found => return .contradiction (cnf.steps found)
    | none => return .failed "The SAT solver's proof uses a step that Matchmark does not cover."
  | _ => return .failed s!"The SAT solver stopped: {answer.out}{answer.err}"

end Matchmark.Prove.Sat
