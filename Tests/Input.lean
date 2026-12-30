/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Obstacle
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

/-- `lb`, `lh`, `lbu` and `lhu` with `a0, 0(a0)`, and `sb` and `sh` with `a0, 0(a1)` -/
def narrow : List Word :=
  [0x00050503#32, 0x00051503#32, 0x00054503#32, 0x00055503#32, 0x00a58023#32, 0x00a59023#32]

def meets (conditions : List Cond) : Bool :=
  match Input.meeting conditions with
  | .ok input => decide (∀ cond ∈ conditions, cond.Holds input.regs)
  | .error _ => false

/-- Why there is no input for these conditions. -/
def reason (conditions : List Cond) : Option String :=
  match Input.meeting conditions with
  | .ok _ => none
  | .error why => some why.text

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

/--
Conditions that no input meets, and the search is sure of it. With each come those that contradict each other, in the
words of `matchmark show`.
-/
def impossible : List (String × List Cond × List String) := [
  ("nothing is below zero", [.below 10 0], ["a0 below 0x00000000 (unsigned)"]),
  ("x0 is never one", [.eq 0 1], ["zero = 0x00000001"]),
  ("two values", [.eq 10 1, .eq 10 2], ["a0 = 0x00000001", "a0 = 0x00000002"]),
  ("a value and a bound that do not fit", [.eq 10 16, .below 10 8],
    ["a0 = 0x00000010", "a0 below 0x00000008 (unsigned)"]),
  ("a value that is no multiple", [.multipleOf 10 4, .eq 10 6], ["a0 a multiple of 4", "a0 = 0x00000006"]),
  ("a value out of a signed range", [.signed 10 8, .eq 10 128],
    ["a0 from -128 to 127 (signed)", "a0 = 0x00000080"]),
  ("two of ten conditions", [.below 11 4, .eq 12 0x100, .multipleOf 10 2, .below 10 8, .signed 10 8,
      .apart ⟨12, 0, 4, .read⟩ ⟨12, 4, 4, .read⟩, .eq 10 16, .multipleOf 10 8, .eq 13 1, .below 13 2],
    ["a0 below 0x00000008 (unsigned)", "a0 = 0x00000010"]),
  ("the same condition twice", [.eq 10 16, .below 10 8, .eq 10 16],
    ["a0 below 0x00000008 (unsigned)", "a0 = 0x00000010"]),
  ("two parts at one register that overlap", [.below 11 4, .apart ⟨10, 0, 8, .write⟩ ⟨10, 4, 8, .read⟩],
    ["no byte in both the 8 bytes from a0 and the 8 bytes from a0 + 4"]),
  ("two parts that overlap where they are", [.eq 10 0x100, .eq 11 0x104, .eq 12 0] ++ apart [(10, 8), (11, 8)],
    ["a0 = 0x00000100", "a1 = 0x00000104", "no byte in both the 8 bytes from a0 and the 8 bytes from a1"]),
  ("a part that overlaps with one at zero", .eq 10 4 :: apart [(0, 8), (10, 8)],
    ["a0 = 0x00000004", "no byte in both the 8 bytes from address 0x00000000 and the 8 bytes from a0"])]

/--
Made-up conditions on `a0` and `a1`, with small numbers. If some numbers meet them, then also some below 8, because
each register can hold the value that it has to equal, or else zero.
-/
def madeUp (seed : Nat) : List Cond := Id.run do
  let mut g := mkStdGen seed
  let mut conditions := []
  for _ in List.range (1 + seed % 6) do
    let (reg, g₁) := randNat g 10 11
    let (kind, g₂) := randNat g₁ 0 3
    let (n, g₃) := randNat g₂ 0 7
    g := g₃
    let reg := BitVec.ofNat 5 reg
    conditions := conditions ++ [match kind with
      | 0 => .eq reg (.ofNat 32 n)
      | 1 => .below reg (.ofNat 32 n)
      | 2 => .multipleOf reg (n + 1)
      | _ => .signed reg (n % 3 + 1)]
  return conditions

/-- Whether numbers below 8 in `a0` and `a1` meet the conditions, by trying all of them. -/
def someMeets (conditions : List Cond) : Bool :=
  (List.range 8).any fun a => (List.range 8).any fun b =>
    let input : Input := { registers := [(10, .ofNat 32 a), (11, .ofNat 32 b)] }
    conditions.all (decide <| ·.Holds input.regs)

/-- What is wrong with the answer for these conditions, if something is. -/
def wrongMeeting (conditions : List Cond) : Option String :=
  match Input.meeting conditions with
  | .ok input =>
    if conditions.all (decide <| ·.Holds input.regs) then none else some "the input does not meet the conditions"
  | .error .notFound => some "the search is not sure"
  | .error (.contradiction named) =>
    if someMeets conditions then some "some input meets the conditions"
    else if named.any (· ∉ conditions) then some "a condition that is not in the list"
    else if someMeets named then some "the named conditions do not contradict each other"
    else if (List.range named.length).any fun i => !someMeets (named.eraseIdx i) then some "a condition too many"
    else none

/-- Two words that are apart, at `a0` and at `a1`. -/
def twoWords : List Cond := apart [(10, 4), (11, 4)]

def suite : Suite where
  name := "inputs"
  run _ := return .all [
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
    .all <| narrow.map fun word =>
      check s!"nor is {word.toHex}" (obstacle (withMemory (claim [add, ret] [load, word, ret])) == none),
    .all <| narrow.map fun word =>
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
      some "no input meets the conditions a0 = 0x00000001 and a0 = 0x00000002"),
    check "the lowest limit of a register counts" (limitOf [.below 10 4, .below 10 100, .below 11 2] 10 == 4),
    check "a register without a limit" (limitOf [.below 10 4] 11 == 2 ^ 32),
    check "a multiple of 4 and of 6" (multipleOf [.multipleOf 10 4, .multipleOf 10 6, .multipleOf 11 5] 10 == 12),
    check "a register that can hold any number" (multipleOf [.multipleOf 10 4] 11 == 1),
    .all <| possible.map fun (label, conditions) =>
      check s!"an input for {label}: {repr (reason conditions)}" (meets conditions),
    .all <| impossible.map fun (label, conditions, named) =>
      let start := if named.length = 1 then "no input meets the condition " else "no input meets the conditions "
      check s!"no input: {label}: {reason conditions}" <|
        reason conditions == some (start ++ " and ".intercalate named),
    .all <| (List.range 500).map fun seed =>
      let wrong := wrongMeeting (madeUp seed)
      check s!"made-up conditions {seed}: {wrong.getD ""}" wrong.isNone,
    check "there are enough made-up conditions of both kinds" <|
      let met := ((List.range 500).filter fun seed => someMeets (madeUp seed)).length
      100 < met && met < 400,
    check "two parts for which the search finds no places" (reason
      ([.below 10 4096, .below 11 4096] ++ apart [(10, 4096), (11, 4096)]) ==
        some "the search found no input that meets the conditions"),
    check "an input that meets the conditions stays as it is" <|
      let input : Input := { registers := [(12, 7), (10, 0x1000), (11, 0x1004)] }
      input.moved twoWords == some input,
    let moved := Input.moved { registers := [(12, 7), (10, 0x1000), (11, 0x1002)], bytes := [(0x1000, 5)] } twoWords
    check s!"only one of two parts moves: {repr moved}" (moved.any fun input =>
      input.regs 12 == 7 && (input.regs 10 == 0x1000 || input.regs 11 == 0x1002) && input.bytes == [(0x1000, 5)] &&
        (input.registers.map (·.1)).eraseDups.length == input.registers.length &&
        twoWords.all (decide <| ·.Holds input.regs)),
    check "a part with a given place does not move" <|
      (Input.moved { registers := [(10, 0x1000), (11, 0x1002)] } (.eq 11 0x1002 :: twoWords)).any
        (·.regs 11 == 0x1002),
    check "a part for which only zero is left" ((Input.moved { registers := [(10, 6), (11, 4)] }
      [.eq 11 4, .below 10 8, .apart ⟨10, 0, 4, .write⟩ ⟨11, 0, 100, .read⟩]).any (·.regs 10 == 0)),
    check "only parts are moved" (Input.moved { registers := [(10, 5)] } [.below 10 4] == none),
    check "bytes in the order of their addresses" (sortedBytes [(7, 1), (0xffffffff, 2), (3, 4), (7, 5)] ==
      [(3, 4), (7, 1), (0xffffffff, 2)])]

end Tests.Input
