/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Plan
import Tests.Code

/-! Checks the order in which a proof follows code whose instructions are not in a good order. -/

set_option autoImplicit false

namespace Tests.Turns

open Matchmark Matchmark.Prove RV32 Code

private def ret : Word := 0x00008067#32

/--
Three rounds. Those in which the lowest bit of `a0` is 0 go back from a place of their own, like a `continue`.
`li a1, 3; 1: addi a1, a1, -1; andi t0, a0, 1; srli a0, a0, 1; beqz t0, 2f; add a2, a2, a1; bnez a1, 1b; j 3f;`
`2: bnez a1, 1b; 3: mv a0, a2; ret`
-/
private def skips : List Word := [addi a1 zero 3, addi a1 a1 (-1), andi t0 a0 1, srli a0 a0 1, beq t0 zero 16,
  add a2 a2 a1, bne a1 zero (-20), jump 8, bne a1 zero (-28), addi a0 a2 0, ret]

/--
The largest of five bytes, as GCC compiles it with `-O1`. The loop starts at `3:`, and both ways through the `if` go
back to `1:`.
`mv a4, a0; lb a0, 0(a0); addi a5, a4, 1; addi a4, a4, 5; j 3f; 1: addi a5, a5, 1; beq a5, a4, 4f;`
`3: lb a3, 0(a5); ble a3, a0, 1b; mv a0, a3; j 1b; 4: ret`
-/
def largest : List Word := [addi a4 a0 0, lb a0 0 a0, addi a5 a4 1, addi a4 a4 5, jump 12, addi a5 a5 1,
  beq a5 a4 20, lb a3 0 a5, bge a0 a3 (-12), addi a0 a3 0, jump (-20), ret]

/-- The order in which the instructions have their turn. The start of a loop is behind the rest of the loop. -/
private def turned : List (String × List Word × List Nat) := [
  ("a loop that goes back from two places", skips, [0, 2, 3, 4, 5, 6, 8, 1, 7, 9, 10]),
  ("a loop that starts in the middle", largest, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7, 11]),
  -- `beqz a1, 2f; 1: add a0, a0, a2; ret; 2: addi a2, a2, 5; j 1b`
  ("a part of an `if` behind the return", [beq a1 zero 12, add a0 a0 a2, ret, addi a2 a2 5, jump (-12)],
    [0, 3, 4, 1, 2]),
  -- `li t0, 2; 1: andi t1, a1, 1; 2: add a0, a0, a2; addi t1, t1, -1; beq t1, a0, 3f; bnez t1, 2b;`
  -- `addi t0, t0, -1; bnez t0, 1b; ret; 3: bnez t0, 1b; ret`
  ("a way out of the inner loop to the start of the outer one", [addi t0 zero 2, andi t1 a1 1, add a0 a0 a2,
    addi t1 t1 (-1), beq t1 a0 20, bne t1 zero (-12), addi t0 t0 (-1), bne t0 zero (-24), ret, bne t0 zero (-32), ret],
    [0, 3, 4, 5, 2, 6, 7, 9, 1, 8, 10]),
  -- `1: addi a0, a0, 1; 2: addi a1, a1, 1; bnez a0, 1b; bnez a1, 2b; ret`
  ("two loops with a part in common", [addi a0 a0 1, addi a1 a1 1, bne a0 zero (-8), bne a1 zero (-8), ret],
    [2, 3, 1, 0, 4])]

/-- Code whose instructions are in a good order -/
private def inOrder : List (String × List Word) := [
  ("no code", []),
  ("no branch", [add a0 a0 a1, ret]),
  ("no return", [add a0 a0 a1]),
  -- `j 1f; ret; 1: add a0, a0, a1; ret`
  ("instructions that no run gets to", [jump 8, ret, add a0 a0 a1, ret]),
  -- `1: beqz a1, 2f; addi a1, a1, -1; j 1b; 2: ret`
  ("a loop that ends at its start", [beq a1 zero 12, addi a1 a1 (-1), jump (-8), ret]),
  -- `j 2f; 1: addi a0, a0, 1; 2: addi a1, a1, -1; bnez a1, 1b; ret`
  ("a loop entered at its last part", [jump 8, addi a0 a0 1, addi a1 a1 (-1), bne a1 zero (-8), ret]),
  -- `1: bnez a0, 1b; ret`
  ("one instruction that goes back to itself", [bne a0 zero 0, ret]),
  -- `1: addi a0, a0, 1; 2: addi a1, a1, 1; bnez a1, 2b; bnez a0, 1b; ret`
  ("a loop in a loop", [addi a0 a0 1, addi a1 a1 1, bne a1 zero (-4), bne a0 zero (-12), ret]),
  -- `1: addi a1, a1, -1; beqz a0, 2f; addi a0, a0, -1; 2: bnez a1, 1b; ret`
  ("an `if` in a loop", [addi a1 a1 (-1), beq a0 zero 8, addi a0 a0 (-1), bne a1 zero (-12), ret]),
  -- `j .-8; ret`
  ("a jump to an address before the code", [jump (-8), ret])]

/-- Up to twelve instructions, many of them branches and jumps to any other one -/
private def madeUp (seed : Nat) : List Word := Id.run do
  let mut g := mkStdGen seed
  let (last, g1) := randNat g 1 11
  g := g1
  let mut code := []
  for index in [0:last] do
    let (kind, g1) := randNat g 0 9
    let (next, g2) := randNat g1 0 last
    g := g2
    let offset := 4 * ((next : Int) - index)
    code := code ++ [if kind < 5 then add a0 a0 a1 else if kind < 8 then bne a0 zero offset else
      if kind < 9 then jump offset else ret]
  return code ++ [ret]

/-- The instructions that `first` leads to through others that are `allowed`, itself included -/
private def leadsTo (ways : Array (List Nat)) (allowed : Nat → Bool) (first : Nat) : List Nat :=
  ways.size.repeat (fun found => (found ++ (found.flatMap (ways[·]!)).filter allowed).eraseDups) [first]

/--
What is wrong with the turns. Each instruction has one of its own, before those that it leads to. Only the start of
a loop comes after them: from its turn back to theirs there are just instructions of the loop.
-/
private def wrong (code : List Word) (turns : List Nat) : Option String :=
  let ways := Sat.ways code
  let turn (index : Nat) := turns.getD index 0
  let all := leadsTo ways (fun _ => true) 0
  if turns.length != code.length then some s!"{turns.length} turns" else
  if (all.map turn).mergeSort != List.range all.length then some "not a turn for each" else
  all.findSome? fun start => ways[start]!.findSome? fun next =>
    all.findSome? fun other =>
      let inside := turn next ≤ turn other && turn other ≤ turn start
      if inside && !(leadsTo ways (turn · ≤ turn start) other).contains start then
        some s!"{other} is between {next} and {start}"
      else none

/--
What is wrong with the loops. Two of them have nothing in common, or one has all of the other. Each way to an earlier
turn, or to its own, goes from the start of a loop into this loop, and without leaving it each part leads to the start.
-/
private def wrongLoops (code : List Word) : Option String :=
  let ways := Sat.ways code
  let (turns, loops) := Sat.allTurns code
  let turn (index : Nat) := turns.getD index 0
  let all := leadsTo ways (fun _ => true) 0
  let inside (loop : Sat.Loop) (index : Nat) : Bool := loop.first ≤ turn index && turn index ≤ loop.last
  let apart (one other : Sat.Loop) : Bool := other.last < one.first ||
    one.last < other.last && (one.last < other.first || other.first ≤ one.first)
  if !loops.Pairwise fun one other => apart one other || apart other one then some s!"the loops {repr loops}" else
  (all.findSome? fun index => (ways[index]!.filter (turn · ≤ turn index)).findSome? fun next =>
    if loops.any fun loop => loop.last == turn index && inside loop next then none
    else some s!"no loop from {index} back to {next}") <|>
  loops.findSome? fun loop => (all.filter (inside loop)).findSome? fun index =>
    let start := (leadsTo ways (inside loop) index).find? (turn · == loop.last)
    if start.any fun start => ways[start]!.any (inside loop) then none
    else some s!"{index} is not in the loop {repr loop}"

/--
What is wrong with the order of the indices. A jump back is at the end of a loop, and nothing behind the jump is in
the same loop.
-/
private def wrongInOrder (code : List Word) : Option String :=
  let ways := Sat.ways code
  (List.range code.length).findSome? fun last => (ways[last]!.filter (· ≤ last)).findSome? fun first =>
    if !(leadsTo ways (fun index => first ≤ index && index ≤ last) first).contains last then
      some s!"{first} does not lead to {last}"
    else (leadsTo ways (first ≤ ·) first).findSome? fun other =>
      let inside := (leadsTo ways (first ≤ ·) other).contains first
      if last < other && inside then some s!"{other} is behind {last}" else none

/-- Loops are followed to their end, although only the counter or the address says how many rounds there are. -/
private def rounds : Result :=
  let followed (memory : List Part) (code : List Word) (input : Input) (steps : Nat) : Result :=
    let claim (left right : List Word) := inMemory memory left right [a0, a1, a2, a3, a4, a5, t0]
    let plans (c : Claim) := (Sat.plans c [input]).toOption
    let left := (plans (claim code [])).map (·.left)
    let right := (plans (claim [] code)).map (·.right)
    let plan : Sat.Plan := { steps := [steps], turns := Sat.turns (claim code []).left }
    check s!"{code.length} instructions, the plan is {repr left} on the left side and {repr right} on the right one"
      (left == some plan && right == some plan)
  .all <|
    -- five steps before the loop, six in each round, and the `ret`
    followed [⟨a0, 0, 5, .read⟩] largest {} 30 ::
    -- one step before the loop, seven in each round, and three behind it
    [0#32, 1#32, 5#32, 7#32].map fun input => followed [] skips { registers := [(a0, input)] } 25

/-- The number of instructions in front of the first way back in a long loop that has two of them -/
private def many : Nat := 20000

private def long : List Word := List.replicate many (addi a0 a0 1) ++
  [beq a1 zero 8, jump (-4 * (many + 1)), beq a2 zero 8, jump (-4 * (many + 3)), ret]

def suite : Suite where
  name := "whose turn it is"
  run _ :=
    let made := (List.range 2000).map madeUp
    let (asTheyAre, others) := made.partition fun (code : List Word) => (Sat.turns code).isEmpty
    return .all <|
      (turned.map fun (name, code, order) =>
        let turns := Sat.turns code
        check s!"{name}: {turns}" (order.map (turns.getD · 0) == List.range code.length)) ++
      (inOrder.map fun (name, code) =>
        let turns := Sat.turns code
        check s!"{name}: {turns}" turns.isEmpty) ++
      (others.map fun (code : List Word) =>
        let found := wrong code (Sat.turns code)
        check s!"{code.map (·.toHex)}: {found.getD ""}" found.isNone) ++
      (made.map fun (code : List Word) =>
        let found := wrong code (Sat.allTurns code).1 <|> wrongLoops code
        check s!"{code.map (·.toHex)} with all turns: {found.getD ""}" found.isNone) ++
      (asTheyAre.map fun (code : List Word) =>
        let found := wrongInOrder code
        check s!"{code.map (·.toHex)} without turns: {found.getD ""}" found.isNone) ++
      [check s!"only {others.length} times an order of its own" (500 ≤ others.length), rounds,
        check "the last instruction leads out of the code" (Sat.ways [add a0 a0 a1, bne a0 zero (-4)] == #[[1], [0]]),
        check "a long loop" (Sat.turns long == (many + 3) :: List.range (many + 3) ++ [many + 4])]

end Tests.Turns
