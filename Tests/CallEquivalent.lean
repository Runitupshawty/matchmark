/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallEquivalent
import Tests.CallDifferent

/-!
Checks the search for proofs that two pieces of code with calls do the same: which pairs get one, and that a pair that
only looks alike gets none.
-/

namespace Tests.CallEquivalent

open Matchmark Matchmark.Prove Tests.Calls Tests.CallDifferent

/-- `return g(2 * x) + 1;` on the left and `return g(2 * x) + 2;` on the right -/
def twiceAndMore : Calls.Claim := { twice with
  right := [⟨0x2000#32, [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00250513#32, 0x01c12083#32,
    0x02010113#32, 0x00008067#32].map .word⟩] }

/-- `return g(2 * x) + 1;` where the right side returns to the address that is in the wrong place of its frame -/
def wrongSlot : Calls.Claim := { twice with
  right := [⟨0x2000#32, [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00150513#32, 0x01812083#32,
    0x02010113#32, 0x00008067#32].map .word⟩] }

/-- The same number with a stack pointer that is 16 too low at the end -/
def lostFrame : Calls.Claim := { twice with
  right := [⟨0x2000#32, [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00150513#32, 0x01c12083#32,
    0x01010113#32, 0x00008067#32].map .word⟩] }

/-- Pairs and whether the solver's answer makes a proof -/
def table : List (String × Calls.Claim × Bool) := [
  ("return g(2 * x) + 1 with a shift and with an addition", twice, true),
  ("return g(2 * x) + 1 and return g(2 * x) + 2", twiceAndMore, false),
  ("the return address from another place in the frame", wrongSlot, false),
  ("a stack pointer that is not back at the end", lostFrame, false),
  ("a number in a protected register and in the stack frame", keptAcrossCall, true),
  ("a register that the called function may change", changedByCall, false),
  ("g(); h(); and h(); g();", otherOrder, false),
  ("g(); and nothing", leftOut, false),
  ("a register that the called function perhaps reads", perhapsRead, false),
  ("a number in the stack frame and below the stack pointer", belowTheStack, false),
  ("an address in the stack among the arguments", addressArgument, false),
  ("an address in the stack that is returned", addressReturned, false)]

/-- Whether the solver finds a contradiction in the question about a claim -/
def settles (w : Workshop) (c : Calls.Claim) : IO (Bool × String) := do
  match CallEquivalent.question c with
  | .error reason => return (false, reason)
  | .ok q => match ← Sat.solve w.dir (w.programs / "cadical") q.problem 60 with
    | .contradiction _ => return (true, "a contradiction")
    | .input _ => return (false, "values that break it")
    | .failed reason => return (false, reason)

def suite : Suite where
  name := "prove code with calls"
  run _ := IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUpCalls dir twice
    .all <$> table.mapM fun (label, c, expected) => do
      let (settled, answer) ← settles w c
      return check s!"{label}: {if expected then "a proof was expected" else "no proof was expected"}, and the \
        answer was: {answer}" (settled == expected)

end Tests.CallEquivalent
