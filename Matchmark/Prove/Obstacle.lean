/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Show

/-!
# Claims that no search can settle

Some claims can be ruled out before any search starts: the model does not cover the code, or there is no input that
meets the conditions.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/-- The conditions that contradict each other, in words. One condition alone is one that nothing meets. -/
def contradictionText (conditions : List String) : String :=
  s!"no input meets the condition{if conditions.length = 1 then "" else "s"} {" and ".intercalate conditions}"

/-- Why there is no input, with the conditions in the words of `matchmark show`. -/
def NoInput.text : NoInput → String
  | .contradiction conditions => contradictionText (conditions.map Show.condition)
  | .notFound => "the search found no input that meets the conditions"

/-- Why the code cannot go on at this instruction, whatever registers and memory hold. -/
def memoryObstacle (c : Claim) : Instr → Option String
  | .load .. | .store .. => if c.memory.isEmpty then some "uses memory, and the claim names none" else none
  | _ => none

/-- Whether an instruction multiplies or divides -/
def Op.multiplies : Op → Bool
  | .mul | .mulh | .mulhsu | .mulhu | .div | .divu | .rem | .remu => true
  | _ => false

/--
What to add if a SAT solver names an input that shows no difference: for code that multiplies or divides, the clauses
do not say what the result is. Empty for other code.
-/
def productNote (code : List Encoded) : String :=
  if code.any fun word => match word.decode with
    | some (.reg op ..) => Op.multiplies op
    | _ => false
  then " The code multiplies or divides, and the SAT solver knows little about the result: mainly that the same two " ++
    "numbers give the same."
  else ""

/-- Why no reachable path returns. Both outcomes of a branch are considered. -/
def codeObstacle (c : Claim) (side : String) (code : List Encoded) : Option String := Id.run do
  let words := code.toArray
  let mut pending : List Nat := [0]
  let mut seen : List Nat := []
  let mut unsupported : List Nat := []
  let mut hasBranch := false
  while !pending.isEmpty do
    let index := pending.head!
    pending := pending.tail!
    if index ∉ seen then
      seen := index :: seen
      match words[index]? with
      | none => pure ()
      | some word =>
        match word.decode with
        | none => unsupported := index :: unsupported
        | some .ret => return none
        | some (.branch _ _ _ offset) =>
          hasBranch := true
          pending := (index + 1) :: ((RV32.target code index offset).toList ++ pending)
        | some (.jump offset) =>
          hasBranch := true
          pending := (RV32.target code index offset).toList ++ pending
        | some i =>
          if (memoryObstacle c i).isSome then unsupported := index :: unsupported
          else pending := (index + 1) :: pending
  match unsupported.mergeSort (· ≤ ·) with
  | index :: _ =>
    let some word := words[index]? | return none
    let instruction := s!"instruction {index + 1} of the {side} code, {word.toHex}"
    match word.decode.bind (memoryObstacle c) with
    | none => return some s!"the model does not cover {instruction}"
    | some reason => return some s!"{instruction}, {reason}"
  | [] =>
    if hasBranch then return some s!"the {side} code does not get to a `ret`"
    else return some s!"the {side} code does not end with `ret`"

/--
Why no input counts, if two parts whose places do not depend on the input hold different numbers in a byte that they
share. That is so if they are at the same register, or at registers that have to equal numbers.
-/
def knownObstacle (c : Claim) (input : Input) : Option String :=
  let settled (k : Known) := k.reg = 0#5 || c.assume.any fun | .eq reg _ => reg = k.reg | _ => false
  let pairs := c.known.zipIdx.flatMap fun (k, i) => (c.known.drop (i + 1)).map (k, ·)
  pairs.findSome? fun (a, b) =>
    if a.reg != b.reg && !(settled a && settled b) then none
    else
      let first := knownBytes { c with known := [a] } input.regs
      let second := knownBytes { c with known := [b] } input.regs
      (first.find? fun (address, byte) => (second.lookup address).any (· ≠ byte)).map fun _ =>
        "no input counts: two parts of memory share a byte, and the claim gives it two different numbers"

/-- Why neither verdict can be proved for this claim, if that is clear without a search. -/
def obstacle (c : Claim) : Option String :=
  codeObstacle c "left" c.left <|> codeObstacle c "right" c.right <|>
    match Input.meeting c.assume with
    | .ok input => knownObstacle c input
    | .error why => some why.text

end Matchmark.Prove
