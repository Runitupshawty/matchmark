/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Load
import Tests.Different

/-!
How the steps of a proof are read, and which of them get a name. That the term made from them is right shows in
the proofs of `Tests/Equivalent.lean`: Lean accepts no other.
-/

set_option autoImplicit false

namespace Tests.Load

open Matchmark.Prove.Sat.Load
open Tests.Different (pick)

deriving instance BEq, Repr for Use
deriving instance BEq, Repr for Step

/-- Lines, how many there are above them, and what has to be read from them. -/
private def lines : List (String × Nat × Option Step) := [
  ("b 3 14", 0, some { first := .given 3 14 }),
  ("d 2 b 3 14 15 d 1 9", 2, some { first := .derived 1, rest := #[(.given 3 14, 15), (.derived 0, 9)] }),
  -- a step cannot use itself, a later one, or one that is not there
  ("d 3", 2, none),
  ("b 0 0 d 4 1", 2, none),
  ("d 0", 2, none),
  -- something is missing or wrong
  ("", 2, none),
  ("b 3", 2, none),
  ("d 1 d 2", 2, none),
  ("d 1 b 3 14", 2, none),
  ("c 1", 2, none),
  ("d x", 2, none)]

/-- Steps in a row: each one resolves what the one before came to with a clause of the problem. -/
private def row (count : Nat) : Array Step :=
  (Array.range count).map fun
    | 0 => { first := .given 0 0 }
    | k + 1 => { first := .derived k, rest := #[(.given 0 k, 0)] }

/-- Made-up steps. Most of them use the one right before them, at any place, and some use others too. -/
private def pickSteps : StateM Nat (Array Step) := do
  let far := 2 + (← pick 30)
  let mut steps := #[]
  for k in [:2 + (← pick 80)] do
    let count ← pick 8
    let place ← pick (count + 1)
    let mut uses := #[]
    for i in [:count + 1] do
      let before := k > 0 && i = place && (← pick 10) > 0
      let another := k > 0 && (← pick far) = 0
      let use ← if before then pure (Use.derived (k - 1))
        else if another then pure (Use.derived (← pick k))
        else pure (Use.given (← pick 5) (← pick 5))
      uses := uses.push use
    let mut rest := #[]
    for use in uses.toList.tail do rest := rest.push (use, ← pick 64)
    steps := steps.push { first := uses[0]!, rest }
  return steps

/-- How many resolutions are inside each other in a step when all steps without a name are written out. -/
private partial def depth (steps : Array Step) (named : Array Bool) (step : Nat) : Nat :=
  let inside : Use → Nat
    | .given .. => 0
    | .derived k => if named[k]! then 0 else depth steps named k
  steps[step]!.rest.foldl (init := inside steps[step]!.first) fun before (clause, _) =>
    max before (inside clause) + 1

/-- What is wrong with the choice of steps that get a name. -/
private def wrong (steps : Array Step) : Option String := Id.run do
  let named := named steps
  if named.size != steps.size then return some "some steps are not there"
  if named.back? != some true then return some "the last step has no name"
  for step in [:steps.size] do
    let users := (List.range steps.size).flatMap fun user =>
      let s := steps[user]!
      (s.first :: s.rest.toList.map (·.1)).filterMap fun use =>
        if use == .derived step then some user else none
    if depth steps named step > deepest then return some s!"step {step} is too deep"
    match named[step]!, users with
    | false, [_] => pure ()
    | false, _ => return some s!"step {step} has no name and is used {users.length} times"
    | true, [user] =>
      if depth steps (named.set! step false) user ≤ deepest then
        return some s!"step {step} has a name that it does not need"
    | true, _ => pure ()
  return none

def suite : Suite where
  name := "steps of a proof"
  run _ := return Result.all <|
    lines.map (fun (line, before, expected) =>
      let found := Step.read before line
      check s!"'{line}' is read as {repr found}" (found == expected)) ++
    [(1, [0]), (25, [24]), (26, [24, 25]), (60, [24, 48, 59])].map (fun (count, expected) =>
      let steps := row count
      let names := (List.range count).filter ((named steps)[·]!)
      check s!"{count} steps in a row: {names} have a name" (names == expected)) ++
    (List.range 300).map fun seed =>
      let found := wrong (pickSteps.run' (1000 * seed)).run
      check s!"made-up steps {seed}: {found.getD ""}" found.isNone

end Tests.Load
