/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

/-!
# Whose turn it is when several places are open

A proof follows code along all its ways, one open place at a time. Where two ways meet they become one, but only
if the first one waits there for the other. The order of the indices does that for the usual `if` and the usual
loop.

It is the wrong order for a loop that goes back to its start from more than one place, such as a loop with a
`continue`. The way that is back first would be a round ahead of the others. Then a counter or an address, which
is the same in every run, would seem to depend on the way. It is also wrong for a part of an `if` that the
compiler has moved behind the code that both ways lead to.

For such code `turns` gives another order, a [weak topological
order](https://doi.org/10.1007/BFb0039704) (Bourdoncle 1993). An instruction comes before those that it leads to,
and a loop is in one piece, with its start at the end. So all ways through a round are done before the next round
begins, and the code behind the loop waits for the last round.

Nothing here is trusted, and nothing is proved about it: with a bad order there is just no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- For each instruction those that can come next, the one with the larger index first. -/
def ways (code : List Encoded) : Array (List Nat) :=
  let next (word : Encoded) (index : Nat) : List Nat :=
    match word.decode with
    | none | some .ret => []
    | some (.jump offset) => (target code index offset).toList
    | some (.branch _ _ _ offset) => (index + 1) :: (target code index offset).toList
    | some _ => [index + 1]
  (code.zipIdx.map fun (word, index) => ((next word index).filter (· < code.length)).mergeSort (· ≥ ·)).toArray

/-- The branches and jumps that go back, each with the index that it goes to. -/
def jumpsBack (ways : Array (List Nat)) : List (Nat × Nat) :=
  ways.toList.zipIdx.flatMap fun (next, index) => (next.filter (· ≤ index)).map (index, ·)

/-- Whether some way from `first` to `last` never goes back. -/
private def leadsTo (ways : Array (List Nat)) (first last : Nat) : Bool := Id.run do
  let mut reached := (Array.replicate ways.size false).set! first true
  for index in [first:last] do
    if reached[index]! then
      for next in ways[index]! do reached := reached.set! next true
  return reached[last]!

/--
Whether the order of the indices will do: each jump back ends a loop and is the only one to its start, and of two
loops with an instruction in common, one is inside the other.
-/
private def inOrder (ways : Array (List Nat)) : Bool :=
  let back := jumpsBack ways
  back.all fun (last, first) => leadsTo ways first last &&
    back.all fun (last', first') => !(first ≤ first' && first' ≤ last && last < last')

/-- A loop. Its instructions have the turns from `first` to `last`, and its start has the last one. -/
structure Loop where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

/-- How far the search for an order is. -/
private structure Search where
  /-- when the search came to each instruction: 0 if it did not yet, and `settled` once it has its turn -/
  numbers : Array Nat
  count : Nat := 0
  /-- the instructions without a turn that the search came to, the last one first -/
  waiting : List Nat := []
  /-- the instructions that have a turn, in this order -/
  order : List Nat := []
  /-- for each loop how many instructions had a turn when its start got one, and when the rest of it had them too -/
  loops : List (Nat × Nat) := []

private def settled : Nat := 2 ^ 62

/--
Gives a turn to this instruction and to all that it leads to, unless it is in a loop whose start is still waiting. The
result is the number of the first instruction that it leads back to, or its own.
-/
private partial def visit (ways : Array (List Nat)) (index : Nat) : StateM Search Nat := do
  modify fun s => { s with
    count := s.count + 1, numbers := s.numbers.set! index (s.count + 1), waiting := index :: s.waiting }
  let own := (← get).count
  let mut least := own
  let mut loop := false
  for next in ways[index]! do
    let number := (← get).numbers[next]!
    let there ← if number = 0 then visit ways next else pure number
    if there ≤ least then
      least := there
      loop := true
  if least = own then
    let inside := (← get).waiting.takeWhile (· != index)
    modify fun s => { s with
      numbers := (inside.foldl (·.set! · 0) s.numbers).set! index settled
      waiting := s.waiting.drop (inside.length + 1)
      order := index :: s.order }
    -- the rest of a loop gets its turns as if its start were not there, and all of them are before the start
    if loop then
      let start := (← get).order.length
      for next in ways[index]! do
        if (← get).numbers[next]! = 0 then discard <| visit ways next
      modify fun s => { s with loops := (start, s.order.length) :: s.loops }
  return least

/-- When each instruction has its turn, and the loops. The code has at least one instruction. -/
def allTurns (code : List Encoded) : List Nat × List Loop :=
  let ways := ways code
  let (_, search) := (visit ways 0).run { numbers := .replicate ways.size 0 }
  let none' := Array.replicate ways.size 0
  let turns := search.order.zipIdx.foldl (fun found (index, turn) => found.set! index turn) none'
  -- the search gives the last turns first
  let count := search.order.length
  (turns.toList, search.loops.map fun (start, rest) => ⟨count - rest, count - start⟩)

/-- When each instruction has its turn, or nothing if that is in the order of the indices. -/
def turns (code : List Encoded) : List Nat := if inOrder (ways code) then [] else (allTurns code).1

end Matchmark.Prove.Sat
