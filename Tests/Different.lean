/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Tests.Samples

/-! Checks the search for an input that shows a difference, and the proof that it does. -/

namespace Tests.Different

open Matchmark Matchmark.Prove Samples

/-- Code in which every result depends on the two before it. -/
def chain : List RV32.Word := (List.replicate 60 [0x00b50533#32, 0x00a585b3#32]).flatten

/-- Claims with a difference, and what they are about. -/
def different : List (String × Claim) := [
  ("another result", claim [0x00150513#32] []),
  -- Three rounds, with a backward branch, before changing a0.
  ("a backward loop", claim [0x00300293#32, 0xfff28293#32, 0xfe029ee3#32,
    0x00150513#32] [] [] [5]),
  ("a backward jump", claim [0x00100293#32, 0x00028663#32, 0xfff28293#32,
    0xff9ff06f#32, 0x00150513#32] [] [] [5]),
  -- If a0 is nonzero the left side loops; zero takes the returning path.
  ("a difference on a returning path", claim [0x00050463#32, 0x0000006f#32,
    0x00100513#32] []),
  ("an unsupported alternative", claim [0x00050463#32, 0x00052503#32,
    0x00100513#32] []),
  ("a branch outside the code on one path", claim [0x00050463#32, 0x0100006f#32,
    0x00100513#32] []),
  ("a register that only the left code writes", claim [0x00140413#32] []),
  -- `li a0, 0`: the left code reads nothing, but `a0` passes through it
  ("a register that only the right code writes", claim [] [0x00000513#32]),
  -- `li ra, 4`
  ("another return address", claim [0x00400093#32] []),
  ("a return address when `ra` may differ", claim [0x00400093#32] [] [] [1]),
  -- `sltiu a0, a0, 1` against `li a0, 0`
  ("a difference that the condition allows", claim [0x00153513#32] [0x00000513#32] [.eq 10 0]),
  ("a difference just below the limit", claim [0x06352513#32] [0x00100513#32] [.below 10 100]),
  -- `lui t0, 0x80000; xor t0, a0, t0; sltiu a0, t0, 1` against `li a0, 0`
  ("a single input", claim [0x800002b7#32, 0x005542b3#32, 0x0012b513#32] [0x00000513#32] []
    [5, 6, 7, 28, 29, 30, 31]),
  -- 60 times `add a0, a0, a1; add a1, a1, a0`, and then `xor a0, a0, a1` against `or a0, a0, a1`
  ("a long chain of results", claim (chain ++ [0x00b54533#32]) (chain ++ [0x00b56533#32]))]

/-- Claims without a difference that the search must not report. -/
def same : List (String × Claim) := [
  ("the same code", claim [] []),
  -- `sltu a0, a0, a1` against `li a0, 0`
  ("a difference that the condition rules out",
    claim [0x00b53533#32] [0x00000513#32] [.eq 11 0]),
  ("a register that may differ", claim [0x00128293#32] [] [] [5]),
  -- `addi x0, x0, 1`
  ("a write to `x0`", claim [0x00100013#32] []),
  -- `ret; addi a0, a0, 1; ret`
  ("code that never runs", claim [ret, 0x00150513#32] []),
  -- `li ra, 2`
  ("another return address that is not a multiple of four", claim [0x00200093#32] []),
  ("a return address that is not a multiple of four", misaligned)]

def suite : Suite where
  name := "search for differences"
  run := do
    let simplified := Different.simplify orAdd [(10#5, 0x7ff#32), (11#5, 0xfff#32), (12#5, 5#32)]
    let found := different.map fun (label, c) => do
      let some input := (← Different.find c 10000).1 | return check s!"{label} is found" false
      IO.FS.withTempDir fun dir => do
        match ← Different.prove (← Workshop.setUp dir c) input 120 with
        | .ok _ => return check label true
        | .error e => return check s!"{label} is proved: {e}" false
    let notFound := same.map fun (label, c) => do
      let (input, tried) ← Different.find c 300
      return check s!"{label} is no difference: {repr input} after {tried} inputs"
        (input.isNone && tried > 1000)
    let refused := [(orAdd, []), (misaligned, [(1#5, 2#32)])].map fun (c, input) => do
      IO.FS.withTempDir fun dir => do
        let answer ← Different.prove (← Workshop.setUp dir c) input 120
        return check s!"{repr input} shows nothing and is not proved" (answer matches .error _)
    let onlyLoop := claim [0x00050463#32, 0x0000006f#32] []
    let loopResult ← Different.find onlyLoop 500
    let preserved ← Different.find (claim [0x00050463#32, 0x00000413#32] [0x00000413#32]) 1000
    return .all [
      check "a conditional write preserves an initial value" preserved.1.isSome,
      check "non-returning inputs do not show a difference" loopResult.1.isNone,
      ← sideBySide (refused ++ found ++ notFound),
      check s!"an input is made simpler: {repr simplified}"
        (simplified == some [(10#5, 1#32), (11#5, 1#32)]),
      check "an input gets a return address that is a multiple of four"
        (Different.simplify orAdd [(1#5, 7#32), (10#5, 1#32), (11#5, 1#32)] ==
          some [(10#5, 1#32), (11#5, 1#32)]),
      check "an input that shows nothing is not made simpler" <|
        (Different.simplify orAdd [(10#5, 1#32), (11#5, 2#32)]).isNone &&
          (Different.simplify misaligned [(1#5, 2#32)]).isNone]

end Tests.Different
