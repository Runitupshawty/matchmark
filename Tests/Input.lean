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

def notFollowed : String := "and Matchmark does not follow loads and stores"

def meets (conditions : List Cond) : Bool :=
  match Input.meeting conditions with
  | some input => decide (∀ cond ∈ conditions, cond.Holds input.regs)
  | none => false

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
    check "a load is one, also in memory that the claim names" (obstacle (withMemory (claim [add, ret] [load, ret])) ==
      some ("instruction 1 of the right code, 00052503, uses memory, " ++ notFollowed)),
    check "a store is one too" (obstacle (withMemory (claim [add, 0x00a5a023#32, ret] [ret])) ==
      some ("instruction 2 of the left code, 00a5a023, uses memory, " ++ notFollowed)),
    check "a condition about a multiple" (obstacle (withMemory (claim [ret] [ret] [.multipleOf 10 4])) ==
      some "the search does not cover multiple-of and apart conditions"),
    check "a condition about two parts" (obstacle (withMemory
      (claim [ret] [ret] [.apart ⟨10, 0, 4, .write⟩ ⟨11, 0, 4, .read⟩])) ==
        some "the search does not cover multiple-of and apart conditions"),
    check "one branch reaches ret" (obstacle (claim [0x00b50463#32, ret] [ret]) == none),
    check "jump outside code cannot return" (obstacle (claim [ret] [0x0080006f#32, ret]) ==
      some "the right code does not get to a `ret`"),
    check "an unknown instruction on one of two ways does not block a return" (obstacle
      (claim [0x00050463#32, unknown, ret] [ret]) == none),
    check "a load on one of two ways does not either" (obstacle
      (claim [0x00050463#32, load, ret] [ret]) == none),
    check "nor does it in memory that the claim names" (obstacle
      (withMemory (claim [0x00050463#32, load, ret] [ret])) == none),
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
    check "nothing is below zero" (!meets [.below 10 0]),
    check "x0 is never one" (!meets [.eq 0 1]),
    check "a value and a bound that fit" (meets [.eq 10 7, .below 10 8, .below 11 1]),
    check "a value and a bound that do not fit" (!meets [.below 10 7, .eq 10 7])]

end Tests.Input
