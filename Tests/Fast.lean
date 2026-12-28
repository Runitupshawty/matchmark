/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Fast
import Tests.Code

/-!
# Tests of the fast runs

What the search for a difference learns from a run apart from its end: which numbers are worth trying, and what
code did before a load or store that the model does not allow, or before it turned out not to return.
-/

set_option autoImplicit false

namespace Tests.Fast

open Matchmark Matchmark.Prove RV32 Samples Code

/-- The memory for all runs here: two words at 0x1000 -/
private def memory : Fast.Memory :=
  { parts := [⟨0x1000#32, 8, true⟩]
    first := fun address =>
      if address = 0x1000#32 then 0x01020304#32 else if address = 0x1004#32 then 0x0a0b0c0d#32 else 0#32 }

private def start : Fast.Values :=
  Fast.valuesOf { registers := [(a0, 0x1000#32), (a1, 0x11223344#32), (a5, 200#32)] }

/-! ## Numbers worth trying -/

/-- Each side loads another word, and each side has a number of its own. -/
private def words : Claim :=
  inMemory (pair .read) [lw a2 0 a0, addi a3 a2 0x321] [lw a2 4 a0, lui a3 0x54321000#32, add a4 a2 a2] []
    [fourAt a0, .below a1 0x7777#32, .eq s1 0x2468ace#32]

/-- Adds a number to `a2` once in each round. -/
private def rounds : Claim :=
  inMemory [] [addi a2 a2 0x123, addi a5 a5 (-1), bne a5 zero (-8)] [] [] []

private def tried : List (String × Claim × Word) := [
  ("every second bit", words, 0xaaaaaaaa#32),
  ("the other bits", words, 0x55555555#32),
  ("a power of two", words, 0x00400000#32),
  ("one more than a power of two", words, 0x00400001#32),
  ("one less than a power of two", words, 0x003fffff#32),
  ("a number in the left code", words, 0x321#32),
  ("a number in the right code", words, 0x54321000#32),
  ("the limit of a condition", words, 0x7777#32),
  ("the largest number below a limit", words, 0x7776#32),
  ("the number that a register has to hold", words, 0x2468ace#32),
  ("what the left code loads", words, 0x01020304#32),
  ("what the right code loads", words, 0x0a0b0c0d#32),
  ("what the left code calculates", words, 0x01020625#32),
  ("what the right code calculates", words, 0x1416181a#32),
  ("a number from the eightieth round of a loop", rounds, 0x123#32 * 80#32)]

/-! ## The registers that count for an address or a comparison -/

private def read : List (Instr × List Reg) := [
  (.reg .add a0 a1 a2, [a1, a2]), (.imm .add a0 a1 1#32, [a1]), (.branch .eq a0 a1 8#32, [a0, a1]),
  (.load .word a1 a0 4#32, [a0]), (.store .word a0 a1 4#32, [a0, a1]), (.lui a0 0x1000#32, []), (.jump 8#32, []),
  (.ret, [])]

/-! ## What a run leaves behind -/

/-- Stores `a1` at the first word and loads the second one, then goes on like this. -/
private def left (rest : List Word) (limit : Nat := 100) : String × Fast.Memory :=
  match (Fast.Side.of (([sw a1 0 a0, lw a2 4 a0] ++ rest).map .word)).run limit start memory with
  | .returned _ memory steps => (s!"after {steps} steps", memory)
  | .late memory => ("late", memory)
  | .outside memory => ("outside", memory)

private def ends : List (String × (String × Fast.Memory) × String) := [
  ("code that returns", left [ret], "after 3 steps"),
  ("a store behind the part", left [sw a1 8 a0, ret], "outside"),
  ("a load behind the part", left [lw a2 8 a0, ret], "outside"),
  ("a loop without an end", left [beq zero zero 0, ret], "late"),
  ("a loop that is not at its end within the limit", left [addi a5 a5 (-1), bne a5 zero (-4), ret], "late"),
  ("code without a return", left [], "late"),
  ("a branch to a place without code", left [beq zero zero 64, ret], "late"),
  ("a word that the model does not cover", left [0#32, ret], "late")]

def suite : Suite where
  name := "fast runs"
  run _ := do
    let numbers (c : Claim) := Fast.numbers c (.of c.left) (.of c.right) start memory
    return .all <|
      tried.map (fun (label, c, value) =>
        check s!"{label} is worth trying: 0x{value.toHex}" ((numbers c).contains value)) ++
      read.map (fun (i, registers) => check s!"{repr i} reads {repr (Fast.reads i)}" (Fast.reads i == registers)) ++
      ends.map fun (label, (how, after), right) =>
        let accesses := after.accesses.toList.map fun access => (access.address, access.size, access.store)
        check s!"{label} ends {how}, with 0x{(after.word 0x1000#32).toHex} in memory and the accesses {accesses}" <|
          how == right && after.word 0x1000#32 == 0x11223344#32 && after.word 0x1004#32 == 0x0a0b0c0d#32 &&
            accesses == [(0x1000#32, 4, true), (0x1004#32, 4, false)]

end Tests.Fast
