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
of two ways.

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
  deriving DecidableEq, Repr

/-- Where the rows of the places come from. -/
structure Trace where
  /-- for each step that made rows, the first of them and the rows that the instruction read, the last step first -/
  made : List (Nat × List Nat) := []
  /--
  the rows that hold one of two others since two places have become one, each with the instruction and the number of
  the register or cell
  -/
  met : List (Nat × Nat × Nat) := []
  /-- the rows with the result of an instruction that gives 0 or 1, each with the instruction and its register -/
  bits : List (Nat × Nat × Nat) := []
  /-- for the start of each loop the rows of the first place there -/
  starts : List (Nat × Rows) := []

/-- With what one step has made. In it the first place does `i` and goes on to one of `next`. -/
def Trace.step (t : Trace) (i : Option Instr) (next : List Nat) (width : Nat) (before after : Paths) : Trace :=
  match before.places with
  | [] => t
  | p :: waiting =>
    let read := match i with
      | some (.reg _ _ a b) => [p.row a.toNat, p.row b.toNat]
      | some (.imm _ _ a _) => [p.row a.toNat]
      | _ => []
    let met := (after.places.filter (next.contains ·.index)).flatMap fun q =>
      (waiting.filter q.meets).flatMap fun one =>
        let changed := (List.range width).filter fun reg => q.row reg != one.row reg
        changed.map fun reg => (q.row reg, q.index, reg)
    let bit := do
      let i ← i
      let rd ← bit? i
      let behind ← Sat.step (before.state p.row) i
      return (behind.row rd.toNat, p.index, rd.toNat)
    { t with
      made := if before.next < after.next then (before.next, read) :: t.made else t.made
      met := met ++ t.met
      bits := bit.toList ++ t.bits }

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
The meeting because of which nobody knows what `row` holds at place `p`: on both ways it was a register's first value
plus a constant. If there are several, this is the first one. If there is none, it is the first of the instructions
with the result 0 or 1 behind which a place does not become two with `split`.
-/
def Trace.meeting (t : Trace) (s : Paths) (split : List Nat) (p : Place) (row : Nat) : Option Meeting := Id.run do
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
      | none => waiting := ((t.made.find? (·.1 ≤ row)).elim [] (·.2)) ++ waiting
  let some (row, _) := t.met.reverse.find? fun (row, _) => found.contains row
    | let bit := t.bits.reverse.find? fun (row, index, _) => seen.contains row && !split.contains index
      return bit.map fun (_, index, reg) => { index := index + 1, reg, rows := none }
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
  let m ← t.meeting s hints.split p row
  let (met, needed) := (turn m.index, turn p.index)
  let loop := loops.foldl (init := none) fun (best : Option Loop) loop =>
    if loop.first ≤ min met needed && max met needed ≤ loop.last &&
      best.all (fun best => loop.last - loop.first < best.last - best.first) then some loop else best
  let part := if met ≤ needed then ⟨met, needed⟩ else loop.getD ⟨needed, met⟩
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
  | none => some { apart, split := hints.split ++ [m.index - 1] }
  | some _ => if hints.apart.contains new then none else some { hints with apart }

end Matchmark.Prove.Sat
