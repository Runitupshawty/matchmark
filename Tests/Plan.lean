/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Plan
import Tests.Samples

/-! Checks how far the ways through code are followed for given test runs, and why they are not. -/

namespace Tests.Plan

open Matchmark Matchmark.Prove RV32 Samples

/-- `a1` holds this at the start, and all other registers hold zero. -/
def rounds (n : Nat) : Input := [(11#5, .ofNat 32 n)]

/-- `andi a1, a1, 3; addi a1, a1, 1; 1: add a0, a0, a2; addi a1, a1, -1; bnez a1, 1b`: one to four rounds -/
def loop : List Word := [0x0035f593#32, 0x00158593#32, 0x00c50533#32, 0xfff58593#32, 0xfe059ce3#32]

/-- `li t0, 2; 1: andi t1, a1, 1; addi t1, t1, 1; 2: add a0, a0, a2; addi t1, t1, -1; bnez t1, 2b;`
`addi t0, t0, -1; bnez t0, 1b`: two rounds, and in each of them one or two of the inner loop -/
def nested : List Word := [0x00200293#32, 0x0015f313#32, 0x00130313#32, 0x00c50533#32, 0xfff30313#32,
  0xfe031ce3#32, 0xfff28293#32, 0xfe0294e3#32]

/-- `li t0, 5; 1: beq a0, t0, 1b`, which ends for every `a0` but 5 -/
def endless : List Word := [0x00500293#32, 0x00550063#32]

/-- `bltu a0, a1, 1f; ecall; 1:`. The model does not cover `ecall`. -/
def unknown : List Word := [0x00b56463#32, 0x00000073#32]

/-- What has to come out: how many steps to take on each side until the first place is given up, and so on. -/
def planned : List (String × Claim × List Input × List Nat × List Nat) := [
  ("no branch", swapped, [[]], [2], [2]),
  -- `bgez a0, 1f; neg a0, a0; 1:`, and all of its three instructions are followed
  ("a branch", claim [0x00055463#32, 0x40a00533#32] [], [[]], [3], [1]),
  -- two steps before the loop, three in each round, and the `ret`
  ("one round", claim loop [], [rounds 0], [5, 1], [1]),
  ("three rounds", claim loop [], [rounds 2], [11, 1], [1]),
  ("the longest of three runs", claim loop [], [rounds 1, rounds 2, rounds 0], [11, 1], [1]),
  ("a loop on the right side", claim [] loop, [rounds 1], [1], [8, 1]),
  -- a condition says how many rounds there are, so there is only one way to go
  ("a known number of rounds", claim loop [] [.eq 11#5 2#32], [rounds 2], [12], [1]),
  -- three steps to the inner loop, three in it, then two and two more to the inner loop
  ("a loop in a loop", claim nested [], [[]], [6, 7, 3], [1]),
  ("a loop that ends for this input", claim endless [], [[]], [2, 1], [1]),
  ("a way to an unknown instruction that no run takes", claim unknown [], [[(11#5, 1#32)]], [1, 1], [1])]

/-- There is no plan, and the reason has these words in it. -/
def refused : List (String × Claim × List Input × List String) := [
  ("a loop that does not end for this input", claim endless [], [[], [(10#5, 5#32)]],
    ["a0 = 0x00000005", "the left code does not return within 4096 steps"]),
  -- `1: addi a0, a0, -1; bnez a0, 1b`
  ("too many rounds", claim [] [0xfff50513#32, 0xfe051ee3#32], [[]],
    ["all registers 0", "the right code does not return within 4096 steps"]),
  ("a run to an unknown instruction", claim unknown [], [[]],
    ["all registers 0", "the left code leads out of the code, or to an instruction that the model does not"])]

def suite : Suite where
  name := "how far to follow a loop"
  run := return .all <|
    (planned.map fun (label, c, inputs, left, right) =>
      let found := Sat.plans c inputs
      check s!"{label}: {repr found}" (found.toOption == some (left, right))) ++
    refused.map fun (label, c, inputs, words) =>
      let found := Sat.plans c inputs
      check s!"{label}: {repr found}" <| match found with
        | .error reason => words.all (reason.contains ·)
        | .ok _ => false

end Tests.Plan
