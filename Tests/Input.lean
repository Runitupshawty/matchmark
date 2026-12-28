/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Tests.Suite

/-! Checks which claims are ruled out before any search starts. -/

namespace Tests.Input

open Matchmark Matchmark.Prove RV32

/-- `add a0, a0, a1` -/
def add : Word := 0x00b50533#32
def ret : Word := 0x00008067#32
/-- `lw a0, 0(a0)` -/
def load : Word := 0x00052503#32

/-- `ecall`, which the model does not cover -/
def unknown : Word := 0x00000073#32
/-- `mul a0, a0, a1` -/
def multiply : Word := 0x02b50533#32

/-- Without a part of memory that the code may use. -/
def claim (left right : List Encoded) (assume : List Cond := []) : Claim :=
  { left, right, assume, mayDiffer := [] }

/-- With four bytes of memory from `a0` that the code may use. -/
def withMemory (c : Claim) : Claim := { c with memory := [⟨10#5, 0#32, 4, .write⟩] }

/-- Loads and stores of less than a word, and what they do: `lb`, `lh`, `lbu` and `lhu` with `a0, 0(a0)`, and `sb`
and `sh` with `a0, 0(a1)` -/
def narrow : List (Word × String) := [
  (0x00050503#32, "loads a byte"), (0x00051503#32, "loads a halfword"), (0x00054503#32, "loads a byte"),
  (0x00055503#32, "loads a halfword"), (0x00a58023#32, "stores a byte"), (0x00a59023#32, "stores a halfword")]

def meets (conditions : List Cond) : Bool :=
  match Input.meeting conditions with
  | .ok input => decide (∀ cond ∈ conditions, cond.Holds input.regs)
  | .error _ => false

/-- Why there is no input for these conditions. -/
def reason (conditions : List Cond) : Option String :=
  match Input.meeting conditions with
  | .ok _ => none
  | .error reason => some reason

/-- Each of these parts of memory, which have so many bytes from a register, is apart from all others. -/
def apart : List (Reg × Nat) → List Cond
  | [] => []
  | (reg, size) :: others =>
    others.map (fun (other, bytes) => .apart ⟨reg, 0, size, .write⟩ ⟨other, 0, bytes, .read⟩) ++ apart others

/-- Three parts of 64 bytes at three registers, each a multiple of 16. -/
def threeParts : List Cond := [10, 11, 12].map (.multipleOf · 16) ++ apart [(10, 64), (11, 64), (12, 64)]

/-- Conditions that some input meets. -/
def possible : List (String × List Cond) := [
  ("a value and a bound that fit", [.eq 10 7, .below 10 8, .below 11 1]),
  ("a value that is a multiple", [.eq 10 12, .multipleOf 10 4]),
  ("two parts side by side at one register", [.apart ⟨10, 0, 8, .write⟩ ⟨10, 8, 8, .read⟩]),
  ("three parts", threeParts),
  -- the only places are 0 for the first part and 2048 for the third
  ("three parts below one limit", [.below 10 4096, .below 11 4096, .below 12 4096, .multipleOf 10 4096,
    .multipleOf 11 16, .multipleOf 12 2048] ++ apart [(10, 16), (11, 1000), (12, 2048)]),
  -- `a0` has only two places, 0 and 2048, but `a1` has to come first
  ("a part behind one that has more places",
    [.below 10 4096, .multipleOf 10 2048, .below 11 1000] ++ apart [(10, 1000), (11, 1040)]),
  -- each part has to be right behind the next one, and the last one at zero
  ("five parts that fit in one order only", ([(10, 65), (11, 49), (12, 33), (13, 17), (14, 1)] : List (Reg × Word)).map
    (fun (reg, limit) => .below reg limit) ++ apart ([10, 11, 12, 13, 14].map (·, 16))),
  -- the second part ends at 0x200, and the first one starts 8 bytes behind `a0`
  ("a part with a single place", [.eq 11 0x100, .below 10 0x1f9,
    .apart ⟨10, 8, 8, .write⟩ ⟨11, -0x100, 0x200, .read⟩]),
  ("a part with a single place at a multiple", [.eq 11 0x100, .below 10 0x201, .multipleOf 10 16,
    .multipleOf 10 4, .apart ⟨10, 8, 8, .write⟩ ⟨11, -0x100, 0x200, .read⟩])] ++
  ([10, 11, 12] : List Reg).flatMap fun reg =>
    (s!"three parts, one of them below 4096 ({reg})", .below reg 4096 :: threeParts) ::
      -- at the start, at the end and in the middle of the memory
      ([0, 0xffffffc0, 0x1230] : List Word).map fun value =>
        (s!"three parts, one of them at {value} ({reg})", .eq reg value :: threeParts)

/-- Conditions that no input meets, and the search is sure of it. -/
def impossible : List (String × List Cond) := [
  ("nothing is below zero", [.below 10 0]),
  ("x0 is never one", [.eq 0 1]),
  ("two values", [.eq 10 1, .eq 10 2]),
  ("a value and a bound that do not fit", [.below 10 7, .eq 10 7]),
  ("a value that is no multiple", [.multipleOf 10 4, .eq 10 6]),
  ("two parts at one register that overlap", [.apart ⟨10, 0, 8, .write⟩ ⟨10, 4, 8, .read⟩]),
  ("two parts that overlap where they are", [.eq 10 0x100, .eq 11 0x104] ++ apart [(10, 8), (11, 8)]),
  ("a part that overlaps with one at zero", .eq 10 4 :: apart [(0, 8), (10, 8)])]

/-- Two words that are apart, at `a0` and at `a1`. -/
def twoWords : List Cond := apart [(10, 4), (11, 4)]

def suite : Suite where
  name := "inputs"
  run := return .all [
    check "covered code has no obstacle" (obstacle (claim [add, ret] [ret]) == none),
    check "a multiplication is covered" (obstacle (claim [multiply, ret] [ret]) == none),
    check "an unknown instruction is named with its place" (obstacle (claim [add, ret] [add, unknown, ret]) ==
      some "the model does not cover instruction 2 of the right code, 00000073"),
    check "a load needs memory" (obstacle (claim [add, ret] [add, load, ret]) ==
      some "instruction 2 of the right code, 00052503, uses memory, and the claim names none"),
    check "a store needs memory" (obstacle (claim [0x00a5a023#32, ret] [ret]) ==
      some "instruction 1 of the left code, 00a5a023, uses memory, and the claim names none"),
    check "memory that the code does not use is no obstacle" (obstacle (withMemory (claim [add, ret] [ret])) == none),
    check "nor is a load of a word in memory that the claim names" (obstacle
      (withMemory (claim [add, ret] [load, ret])) == none),
    check "nor is a store of a word" (obstacle (withMemory (claim [add, 0x00a5a023#32, ret] [ret])) == none),
    .all <| narrow.map fun (word, does) =>
      let found := obstacle (withMemory (claim [add, ret] [load, word, ret]))
      check s!"{word.toHex} in memory that the claim names: {found}" (found ==
        some s!"instruction 2 of the right code, {word.toHex}, {does}, and proofs cover only whole words"),
    .all <| narrow.map fun (word, _) =>
      let found := obstacle (claim [word, ret] [ret])
      check s!"{word.toHex} without memory: {found}" (found ==
        some s!"instruction 1 of the left code, {word.toHex}, uses memory, and the claim names none"),
    check "conditions about addresses are no obstacle" (obstacle (withMemory
      (claim [ret] [ret] threeParts)) == none),
    check "one branch reaches ret" (obstacle (claim [0x00b50463#32, ret] [ret]) == none),
    check "jump outside code cannot return" (obstacle (claim [ret] [0x0080006f#32, ret]) ==
      some "the right code does not get to a `ret`"),
    check "an unknown instruction on one of two ways does not block a return" (obstacle
      (claim [0x00050463#32, unknown, ret] [ret]) == none),
    check "a load on one of two ways does not either" (obstacle
      (claim [0x00050463#32, load, ret] [ret]) == none),
    check "nor does it in memory that the claim names" (obstacle
      (withMemory (claim [0x00050463#32, load, ret] [ret])) == none),
    check "nor does a load of a byte" (obstacle
      (withMemory (claim [0x00050463#32, 0x00054503#32, ret] [ret])) == none),
    check "a loop with no exit cannot return" (obstacle (claim [0x0000006f#32] [ret]) ==
      some "the left code does not get to a `ret`"),
    check "code without ret" (obstacle (claim [add] [ret]) ==
      some "the left code does not end with `ret`"),
    check "empty code" (obstacle (claim [ret] []) ==
      some "the right code does not end with `ret`"),
    check "code after ret does not matter" (obstacle (claim [ret, unknown] [add, ret, add]) == none),
    check "the first of two obstacles" (obstacle (claim [ret] [unknown, load, ret, unknown]) ==
      some "the model does not cover instruction 1 of the right code, 00000073"),
    check "conditions nobody meets" (obstacle (claim [ret] [ret] [.eq 10 1, .eq 10 2]) ==
      some "no input meets the conditions"),
    check "the lowest limit of a register counts" (limitOf [.below 10 4, .below 10 100, .below 11 2] 10 == 4),
    check "a register without a limit" (limitOf [.below 10 4] 11 == 2 ^ 32),
    check "a multiple of 4 and of 6" (multipleOf [.multipleOf 10 4, .multipleOf 10 6, .multipleOf 11 5] 10 == 12),
    check "a register that can hold any number" (multipleOf [.multipleOf 10 4] 11 == 1),
    .all <| possible.map fun (label, conditions) =>
      check s!"an input for {label}: {repr (reason conditions)}" (meets conditions),
    .all <| impossible.map fun (label, conditions) =>
      check s!"no input: {label}" (reason conditions == some "no input meets the conditions"),
    check "two parts for which the search finds no places" (reason
      ([.below 10 4096, .below 11 4096] ++ apart [(10, 4096), (11, 4096)]) ==
        some "the search found no input that meets the conditions"),
    check "an input that meets the conditions stays as it is" <|
      let input : Input := [(12, 7), (10, 0x1000), (11, 0x1004)]
      input.moved twoWords == some input,
    let moved := Input.moved [(12, 7), (10, 0x1000), (11, 0x1002)] twoWords
    check s!"only one of two parts moves: {repr moved}" (moved.any fun input =>
      input.regs 12 == 7 && (input.regs 10 == 0x1000 || input.regs 11 == 0x1002) &&
        (input.map (·.1)).eraseDups.length == input.length && twoWords.all (decide <| ·.Holds input.regs)),
    check "a part with a given place does not move" <|
      (Input.moved [(10, 0x1000), (11, 0x1002)] (.eq 11 0x1002 :: twoWords)).any (·.regs 11 == 0x1002),
    check "a part for which only zero is left" ((Input.moved [(10, 6), (11, 4)]
      [.eq 11 4, .below 10 8, .apart ⟨10, 0, 4, .write⟩ ⟨11, 0, 100, .read⟩]).any (·.regs 10 == 0)),
    check "only parts are moved" (Input.moved [(10, 5)] [.below 10 4] == none)]

end Tests.Input
