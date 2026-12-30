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
def rounds (n : Nat) : Input := { registers := [(11#5, .ofNat 32 n)] }

/-- `andi a1, a1, 3; addi a1, a1, 1; 1: add a0, a0, a2; addi a1, a1, -1; bnez a1, 1b`: one to four rounds -/
def loop : List Word := [0x0035f593#32, 0x00158593#32, 0x00c50533#32, 0xfff58593#32, 0xfe059ce3#32]

/-- `li t0, 2; 1: andi t1, a1, 1; addi t1, t1, 1; 2: add a0, a0, a2; addi t1, t1, -1; bnez t1, 2b;`
`addi t0, t0, -1; bnez t0, 1b`: two rounds, and in each of them one or two of the inner loop -/
def nested : List Word := [0x00200293#32, 0x0015f313#32, 0x00130313#32, 0x00c50533#32, 0xfff30313#32,
  0xfe031ce3#32, 0xfff28293#32, 0xfe0294e3#32]

/-- `li t0, 5; 1: beq a0, t0, 1b`, which ends for every `a0` but 5 -/
def endless : List Word := [0x00500293#32, 0x00550063#32]

/-- `li t0, 2047; 1: addi t0, t0, -1; bnez t0, 1b`, which takes 4096 steps with the `ret` -/
def long : List Word := [0x7ff00293#32, 0xfff28293#32, 0xfe029ee3#32]

/-- `1: beqz a1, 2f; addi a1, a1, -1; j 1b; 2:` -/
def jumpsBack : List Word := [0x00058663#32, 0xfff58593#32, 0xff9ff06f#32]

/--
`li t0, 800; 1: andi t1, a0, 1; beqz t1, 2f`, then twenty times `addi a1, a1, 1`, and
`2: add a0, a0, a2; addi t0, t0, -1; bnez t0, 1b`. With `a0 = a2 = 0` a run takes 4002 steps, but the places go
through the twenty instructions in every round.
-/
def manyWays : List Word :=
  [0x32000293#32, 0x00157313#32, 0x04030a63#32] ++ .replicate 20 0x00158593#32 ++
    [0x00c50533#32, 0xfff28293#32, 0xfa0290e3#32]

/-- `1: beqz a1, 2f; sw zero, 0(a0); addi a0, a0, 4; addi a1, a1, -1; j 1b; 2:`, a word more in each round -/
def fills : Claim :=
  { claim [0x00058a63#32, 0x00052023#32, 0x00450513#32, 0xfff58593#32, 0xff1ff06f#32] [] with
    memory := [⟨10#5, 0#32, 4096, .write⟩]
    assume := [.multipleOf 10#5 4] }

/-- `bltu a0, a1, 1f; ecall; 1:`. The model does not cover `ecall`. -/
def unknown : List Word := [0x00b56463#32, 0x00000073#32]

/-- What has to come out: how many steps to take on each side until the first place is given up, and so on. -/
def planned : List (String × Claim × List Input × List Nat × List Nat) := [
  ("no branch", swapped, [{}], [2], [2]),
  -- `bgez a0, 1f; neg a0, a0; 1:`, and all of its three instructions are followed
  ("a branch", claim [0x00055463#32, 0x40a00533#32] [], [{}], [3], [1]),
  -- two steps before the loop, three in each round, and the `ret`
  ("one round", claim loop [], [rounds 0], [5, 1], [1]),
  ("three rounds", claim loop [], [rounds 2], [11, 1], [1]),
  ("the longest of three runs", claim loop [], [rounds 1, rounds 2, rounds 0], [11, 1], [1]),
  ("a loop on the right side", claim [] loop, [rounds 1], [1], [8, 1]),
  -- a condition says how many rounds there are, so there is only one way to go
  ("a known number of rounds", claim loop [] [.eq 11#5 2#32], [rounds 2], [12], [1]),
  -- three steps to the inner loop, three in it, then two and two more to the inner loop
  ("a loop in a loop", claim nested [], [{}], [6, 7, 3], [1]),
  ("a loop that ends for this input", claim endless [], [{}], [2, 1], [1]),
  -- three steps in each round, and three more until the place that stays in the loop is at its start again
  ("a loop that jumps back", claim jumpsBack [], [rounds 2], [9, 1], [1]),
  ("as many steps as there may be", claim long [], [{}], [4096], [1]),
  -- `bltu a0, a1, 1f; ret`, and the run does not take the branch
  ("a branch out of the code that no run takes", claim [0x00b56463#32] [], [{}], [2], [1]),
  ("a way to an unknown instruction that no run takes", claim unknown [], [rounds 1], [1, 1], [1]),
  -- `bltu a0, a1, 1f; lw a0, 0(a0); 1:`
  ("a way to a load that no run takes", withMemory (claim [0x00b56463#32, 0x00052503#32] []), [rounds 1],
    [1, 1], [1]),
  -- `mul a0, a0, a1`
  ("a product of two numbers that the claim fixes", claim [0x02b50533#32] [] [.eq 10#5 2#32, .eq 11#5 3#32],
    [{ registers := [(10#5, 2#32), (11#5, 3#32)] }], [2], [1])]

/-- There is no plan, and the reason has these words in it. -/
def refused : List (String × Claim × List Input × List String) := [
  ("a loop that does not end for this input", claim endless [], [{}, { registers := [(10#5, 5#32)] }],
    ["a0 = 0x00000005", "the left code does not return within 4096 steps"]),
  -- `1: addi a0, a0, -1; bnez a0, 1b`
  ("too many rounds", claim [] [0xfff50513#32, 0xfe051ee3#32], [{}],
    ["all registers 0", "the right code does not return within 4096 steps"]),
  -- `nop`
  ("one step more than there may be", claim (0x00000013#32 :: long) [], [{}],
    ["all registers 0", "the left code does not return within 4096 steps"]),
  ("too many ways", claim manyWays [], [{}],
    ["The left code can take so many ways that Matchmark does not follow all of them."]),
  ("too many places in memory", fills, [rounds 800],
    ["The left code changes so much on its way that Matchmark does not follow all of it", "places in memory"]),
  ("a run to an unknown instruction", claim unknown [], [rounds 1, {}],
    ["all registers 0", "the left code gets to instruction 2, 00000073, which the model does not cover"]),
  -- `lw a0, 0(a0)`
  ("a run to a load", claim [] [0x00052503#32], [{}],
    ["the right code gets to instruction 1, 00052503, which uses memory, and the claim names none"]),
  ("a run to a load in memory that the claim names", withMemory (claim [] [0x00052503#32]), [{}],
    ["the right code gets to instruction 1, 00052503, which loads from the four bytes at a0, and no condition " ++
      "says that this is a multiple of 4"]),
  -- `mul a0, a0, a1`, where the claim fixes one of the two numbers
  ("a run to a product", claim [] [0x02b50533#32] [.eq 10#5 2#32], [{ registers := [(10#5, 2#32)] }],
    ["the right code gets to instruction 1, 02b50533, which multiplies or divides numbers that depend on the input"]),
  -- `add a0, a0, a1`, and no `ret`
  ("a run past the end", { swapped with left := [0x00b50533#32] }, [{}],
    ["the left code gets to instruction 1, 00b50533, which leads out of the code"]),
  -- `mul a0, a0, a1`, and no `ret`
  ("a product past the end", { swapped with left := [0x02b50533#32] }, [{}],
    ["the left code gets to instruction 1, 02b50533, which leads out of the code"]),
  -- `j 1f; ret`
  ("a jump out of the code", claim [0x0080006f#32] [], [{}],
    ["the left code gets to instruction 1, 0080006f, which leads out of the code"]),
  -- `bltu a0, a1, 1f; ret`, and one of the runs takes the branch
  ("a branch out of the code", claim [0x00b56463#32] [], [{}, rounds 1],
    ["a1 = 0x00000001", "the left code gets to instruction 1, 00b56463, which leads out of the code"]),
  -- `j 2f; 1: ret; 2: bne a0, a1, .-4`, and the run does not take the branch
  ("a run past a last branch", { swapped with right := [0x0080006f#32, ret, 0xfeb51ee3#32] }, [{}],
    ["all registers 0", "the right code gets to instruction 3, feb51ee3, which leads out of the code"])]

def suite : Suite where
  name := "how far to follow a loop"
  run _ := return .all <|
    (planned.map fun (label, c, inputs, left, right) =>
      let found := Sat.plans c inputs
      check s!"{label}: {repr found}" (found.toOption == some ⟨[], { steps := left }, { steps := right }⟩)) ++
    refused.map fun (label, c, inputs, words) =>
      let found := Sat.plans c inputs
      check s!"{label}: {repr found}" <| match found with
        | .error reason => words.all (reason.contains ·)
        | .ok _ => false

end Tests.Plan
