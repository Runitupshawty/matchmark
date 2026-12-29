/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Paths
import Matchmark.Prove.Sat.Turns
import Std.Data.HashMap

/-!
# Which places to keep apart

A loop over a string with escape signs goes on by one byte in some rounds and by two in others. So two ways can
meet with different numbers in the register that holds the address. If they become one place, this register gets a
new row, and nobody knows any more which cell of memory it stands for.

The two can also stay two places, each with an address that is known. A plan says where: between two turns, places
with different numbers in one register or cell do not become one. The place with the smaller number goes first, so
the others wait for it, and rounds that have come equally far still become one.

Here the search finds out which register that is. From an address that is not known it goes back to the first meeting
of two ways on which the number was known. The places then stay apart from there to the instruction that needs the
address, or in the whole loop if the way there leads through its start.

An address can also depend on the result of a comparison, as in `p += (c == 92)`. If there is no such meeting, the
search looks for an instruction with the result 0 or 1. Behind it one place becomes two, which stay apart like those
of two ways, but only until the number has moved on to another register if that is in the same round of a loop.

Nothing here is trusted, and nothing is proved about it: with a bad choice there is just no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- What a plan needs besides the numbers of steps for the walk to know each address. -/
structure Hints where
  /-- the parts of the code in which places with different numbers in a register stay apart -/
  apart : List Apart := []
  /-- the instructions behind which a place becomes two -/
  split : List Nat := []
  /-- the loads and stores that take a number of a table -/
  tables : List Table := []
  deriving DecidableEq, Repr

/-- An instruction that calculates, with the rows that it had in one step -/
structure Done where
  /-- the instruction -/
  index : Nat
  /-- the number of the register that it sets -/
  reg : Nat
  /-- the row of the result -/
  row : Nat
  /-- the numbers of the registers that it reads, each with its row -/
  read : List (Nat × Nat)
  /-- The instruction alone says that the result is 0 or 1. -/
  bit : Bool

/-- Where the rows of the places come from. -/
structure Trace where
  /-- the instructions that calculate, the last step first -/
  done : List Done := []
  /--
  the rows that hold one of two others since two places have become one, each with the instruction and the number of
  the register or cell
  -/
  met : List (Nat × Nat × Nat) := []
  /-- for the start of each loop the rows of the first place there -/
  starts : List (Nat × Rows) := []

/-- With one more step. In it the first place does `i` and goes on to one of `next`. -/
def Trace.step (t : Trace) (i : Option Instr) (next : List Nat) (width : Nat) (before after : Paths) : Trace :=
  match before.places with
  | [] => t
  | p :: waiting =>
    let done : Option Done := do
      let i ← i
      let (rd, regs) ← match i with
        | .reg _ rd a b => some (rd, [a.toNat, b.toNat])
        | .imm _ rd a _ => some (rd, [a.toNat])
        | _ => none
      let behind ← Sat.step (before.state p.row) i
      return ⟨p.index, rd.toNat, behind.row rd.toNat, regs.map fun reg => (reg, p.row reg), (bit? i).isSome⟩
    let met := (after.places.filter (next.contains ·.index)).flatMap fun q =>
      (waiting.filter q.meets).flatMap fun one =>
        let changed := (List.range width).filter fun reg => q.row reg != one.row reg
        changed.map fun reg => (q.row reg, q.index, reg)
    { t with done := done.toList ++ t.done, met := met ++ t.met }

/-- The run comes to the start of a loop. -/
def Trace.start (t : Trace) (p : Place) : Trace :=
  if t.starts.any (·.1 == p.index) then t else { t with starts := (p.index, p.row) :: t.starts }

/-- Two ways that have become one, although a register or cell held different numbers on them. -/
structure Meeting where
  /-- the instruction -/
  index : Nat
  /-- the number of the register or cell -/
  reg : Nat
  /-- its row on the one way and on the other one, or nothing if the instruction before has set it to 0 or 1 -/
  rows : Option (Nat × Nat)
  /--
  the last instruction that needs the 0 or 1, if the number is in another register before the loop begins its next
  round
  -/
  last : Option Nat := none

/--
The last instruction that needs what is in register `reg` at the instruction `index`, where it is `row`. The rows of
`seen` lead from there to an address. There is no such instruction if the next round of a loop needs the register.
-/
def Trace.last (t : Trace) (turn : Nat → Nat) (seen : List Nat) (index reg row : Nat) : Option Nat := Id.run do
  let mut held := row
  let mut last := none
  for d in t.done.reverse do
    if d.read.contains (reg, held) && seen.contains d.row then
      if turn d.index < turn index then return none
      if d.reg == reg then held := d.row
      last := some d.index
  return last

/--
The meeting because of which nobody knows what `row` holds at place `p`: on both ways it was a register's first value
plus a constant. If there are several, this is the first one. If there is none, it is the first of the instructions
with the result 0 or 1 behind which a place does not become two with `split`.
-/
def Trace.meeting (t : Trace) (s : Paths) (turn : Nat → Nat) (split : List Nat) (p : Place) (row : Nat) :
    Option Meeting := Id.run do
  let known (row : Nat) : Bool := (Total.origin s.sums row).1 < 32
  let choices : Std.HashMap Nat (Nat × Nat) := .ofList <| s.facts.all.filterMap fun
    | .choice _ x y z => some (z, x, y)
    | _ => none
  let mut waiting := [row]
  let mut seen : List Nat := []
  let mut found : Std.HashMap Nat (Nat × Nat) := {}
  while !waiting.isEmpty do
    let row := waiting.head!
    waiting := waiting.tail!
    if !known row && !seen.contains row then
      seen := row :: seen
      match choices[row]? with
      | some (x, y) => if known x && known y then found := found.insert row (x, y) else waiting := x :: y :: waiting
      -- an instruction that adds zero has the row of another one, and only the first one with the row made it
      | none => waiting := ((t.done.reverse.find? (·.row == row)).elim [] (·.read.map (·.2))) ++ waiting
  let some (row, _) := t.met.reverse.find? fun (row, _) => found.contains row
    | let bit := t.done.reverse.find? fun d => d.bit && seen.contains d.row && !split.contains d.index
      return bit.map fun { index, reg, row, .. } =>
        { index := index + 1, reg, rows := none, last := t.last turn seen (index + 1) reg row }
  let some rows := found[row]? | return none
  let there := t.met.filter (·.1 == row)
  -- several can hold the same number: a copy that is still needed counts, and a cell more than a register
  let needed := there.filter fun (_, _, reg) => seen.contains (p.row reg)
  let last := (if needed.isEmpty then there else needed).foldl (init := none) fun best (_, index, reg) =>
    if best.any fun (m : Nat × Nat) => reg ≤ m.2 then best else some (index, reg)
  return last.map fun (index, reg) => { index, reg, rows := some rows }

/-- These turns, and all those of each loop that has some of them. A loop that has all of them does not count. -/
def wholeLoops (loops : List Loop) (turns : Loop) : Loop :=
  loops.foldl (init := turns) fun turns loop =>
    let elsewhere := loop.last < turns.first || turns.last < loop.first
    if elsewhere || loop.first ≤ turns.first && turns.last ≤ loop.last then turns
    else ⟨min turns.first loop.first, max turns.last loop.last⟩

/--
What has to stay apart so that it is known what `row` holds at place `p`: these are `hints` with one more register or
cell. The largest part of the code comes first, since the rounds of an outer loop come before those of an inner one.
-/
def Trace.hints (t : Trace) (s : Paths) (turns : List Nat) (loops : List Loop) (hints : Hints) (p : Place)
    (row : Nat) : Option Hints := do
  let turns := turns.toArray
  let turn (index : Nat) : Nat := turns.getD index index
  let m ← t.meeting s turn hints.split p row
  let (met, needed) := (turn m.index, turn p.index)
  let loop := loops.foldl (init := none) fun (best : Option Loop) loop =>
    if loop.first ≤ min met needed && max met needed ≤ loop.last &&
      best.all (fun best => loop.last - loop.first < best.last - best.first) then some loop else best
  let part := if met ≤ needed then ⟨met, needed⟩ else
    match m.last with
    | some index => ⟨met, turn index⟩
    | none => loop.getD ⟨needed, met⟩
  let (same, others) := hints.apart.partition fun a =>
    a.reg == m.reg && a.first ≤ part.last + 1 && part.first ≤ a.last + 1
  -- whether the number gets smaller from round to round
  let start := loop.bind fun loop => t.starts.find? fun (index, _) => turn index == loop.last
  let down := match m.rows with
    | none => same.any (·.down)
    | some rows => start.any fun (_, first) =>
      let (base, plus) := Total.origin s.sums (first m.reg)
      let moved (row : Nat) : Int := ((Total.origin s.sums row).2 - plus).toInt
      let (one, other) := (moved rows.1, moved rows.2)
      base < 32 && one ≤ 0 && other ≤ 0 && (one < 0 || other < 0)
  let part := same.foldl (init := part) fun part a => ⟨min part.first a.first, max part.last a.last⟩
  let part := wholeLoops loops part
  let new : Apart := { first := part.first, last := part.last, reg := m.reg, down }
  let apart := (others ++ [new]).mergeSort fun a b => b.last - b.first ≤ a.last - a.first
  match m.rows with
  | none => some { hints with apart, split := hints.split ++ [m.index - 1] }
  | some _ => if hints.apart.contains new then none else some { hints with apart }

end Matchmark.Prove.Sat
