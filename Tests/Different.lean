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

/--
Counts down from `n` and then puts `result` into `a0`: `li t0, n; addi t0, t0, -1; bnez t0, -4; li a0,
result`. With the `ret` behind it this takes `2 * n + 3` steps.
-/
def countdown (n result : Nat) : List RV32.Word :=
  [.ofNat 32 (n * 2 ^ 20 + 0x293), 0xfff28293#32, 0xfe029ee3#32, .ofNat 32 (result * 2 ^ 20 + 0x513)]

/-- `nop`, and then a loop: this takes exactly as many steps as the limit allows. -/
def lastStep : Claim := claim (0x00000013#32 :: countdown 2046 1) (0x00000013#32 :: countdown 2046 2)

/-- One step more. -/
def oneStepTooMany : Claim := claim (countdown 2047 1) (countdown 2047 2)

/-- `beqz a0, 8; j .`. Only zero gets to the end. -/
def endless : Claim := claim [0x00050463#32, 0x0000006f#32] []

/--
Two loops that both leave -1 in `t0`: `andi t0, a0, 7; 1: addi t0, t0, -1; bgez t0, 1b` against the same with
`andi t0, a1, 15`. The left side has one to eight rounds, and the right side one to sixteen.
-/
def rounds : Claim := claim [0x00757293#32, 0xfff28293#32, 0xfe02dee3#32]
  [0x00f5f293#32, 0xfff28293#32, 0xfe02dee3#32]

/--
`1: addi a2, a2, -1; add a0, a0, a1; bnez a2, 1b` for two rounds, where only the `add` has 32 bits, against
this code and `li a2, 0`.
-/
def twoRounds (sums : List RV32.Word) : Claim :=
  claim [0x167d#16, 0x00b50533#32, 0xfe6d#16] (sums ++ [0x00000613#32]) [.eq 12 2]

/-- `slti a0, a0, 10; xori a0, a0, 1; ret` -/
def greaterThanNine : List RV32.Word := [0x00a52513#32, 0x00154513#32, ret]

/-- The same behind `slli a0, a0, 24; srai a0, a0, 24`, which extends the sign of the lowest byte. -/
def extendedFirst : List RV32.Word := [0x01851513#32, 0x41855513#32] ++ greaterThanNine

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
  ("a claim that names memory", withMemory orAdd),
  ("a load on another path in memory that the claim names", withMemory (claim [0x00050463#32, 0x00052503#32,
    0x00100513#32] [])),
  ("a register that only the left code writes", claim [0x00140413#32] []),
  -- `li a0, 0`: the left code reads nothing, but `a0` passes through it
  ("a register that only the right code writes", claim [] [0x00000513#32]),
  -- `li ra, 4`
  ("another return address", claim [0x00400093#32] []),
  ("a return address when `ra` may differ", claim [0x00400093#32] [] [] [1]),
  -- `sltiu a0, a0, 1` against `li a0, 0`
  ("a difference that the condition allows", claim [0x00153513#32] [0x00000513#32] [.eq 10 0]),
  ("a difference just below the limit", claim [0x06352513#32] [0x00100513#32] [.below 10 100]),
  -- `andi a0, a0, 3` against `li a0, 0`
  ("the lowest bits", claim [0x00357513#32] [0x00000513#32]),
  -- `snez a0, a0` against `li a0, 0`
  ("a multiple of 1024 that is not zero", claim [0x00a03533#32] [0x00000513#32] [.multipleOf 10 1024]),
  ("another result with two words that are apart", claim [0x00150513#32] []
    [.apart ⟨10, 0, 4, .read⟩ ⟨11, 0, 4, .read⟩]),
  -- `slli a0, a0, 4; or a0, a0, a1; slli a0, a0, 4; or a0, a0, a2; or a0, a0, a3; lui t0, 0xa0001;`
  -- `addi t0, t0, -1171; xor a0, a0, t0; sltiu a0, a0, 1` against `li a0, 0`. Only 11, 6, 13 and 0xa0000000 show
  -- it, which is one of 65,536 inputs that meet the conditions.
  -- `slti a0, a0, 10; xori a0, a0, 1`, which is `x > 9`, against the same after `slli a0, a0, 24; srai a0, a0, 24`
  ("a sign extension that no condition makes needless", claim greaterThanNine extendedFirst),
  -- `slti a0, a0, 0` after `slli a0, a0, 24; srai a0, a0, 24` against without, for numbers of 16 bits
  ("a shorter extension than the signed range",
    claim (extendedFirst.take 2 ++ greaterThanNine) greaterThanNine [.signed 10 16]),
  ("a single input that meets the conditions", claim [0x00451513#32, 0x00b56533#32, 0x00451513#32,
      0x00c56533#32, 0x00d56533#32, 0xa00012b7#32, 0xb6d28293#32, 0x00554533#32, 0x00153513#32]
    [0x00000513#32] [.below 10 16, .below 11 16, .below 12 16, .multipleOf 13 (2 ^ 28)] [5]),
  -- `lui t0, 0x80000; xor t0, a0, t0; sltiu a0, t0, 1` against `li a0, 0`
  ("a single input", claim [0x800002b7#32, 0x005542b3#32, 0x0012b513#32] [0x00000513#32] []
    [5, 6, 7, 28, 29, 30, 31]),
  -- multiplications and divisions, signed against unsigned
  ("`div` against `divu`", quotients),
  ("`rem` against `remu`", claim [0x02b56533#32] [0x02b57533#32]),
  ("`mulh` against `mulhu`", claim [0x02b51533#32] [0x02b53533#32]),
  ("`mulh` against `mulhsu`", claim [0x02b51533#32] [0x02b52533#32]),
  ("`mulhsu` with its numbers in the other order", claim [0x02b52533#32] [0x02a5a533#32]),
  -- `xor a0, a0, a1` against `li a0, 0`
  ("xor different rows is not zero", claim [0x00b54533#32] [0x00000513#32]),
  -- `mul a0, a0, a1` against `add a0, a0, a1`
  ("a product against a sum", claim [0x02b50533#32] [0x00b50533#32]),
  -- `div a0, a0, a1` against `divu a0, a0, a1` for the smallest number, which only -1 and others below 0 show
  ("`div` against `divu` for the smallest number", { quotients with assume := [.eq 10 0x80000000, .eq 11 0xffffffff] }),
  -- `beqz a0, 1f; addi a0, a0, 1; 1: add a0, a0, a1` in both sizes, and then with `bnez`
  ("a 16-bit branch the other way", claim [0xc111#16, 0x0505#16, 0x952e#16]
    [0x00051463#32, 0x00150513#32, 0x00b50533#32]),
  ("a 16-bit branch back and one sum", twoRounds [0x00b50533#32]),
  -- `addi a0, a0, 1; ret` against `ret`
  ("16-bit code with another result", { left := [0x0505#16, 0x8082#16], right := [0x8082#16],
                                        assume := [], mayDiffer := [] }),
  -- 60 times `add a0, a0, a1; add a1, a1, a0`, and then `xor a0, a0, a1` against `or a0, a0, a1`
  ("a long chain of results", claim (chain ++ [0x00b54533#32]) (chain ++ [0x00b56533#32]))]

/-- Claims for which the search must not report a difference, and what its runs come to. -/
def same : List (String × Claim × (Search.Trials Input → Bool)) := [
  ("the same code", claim [] [], fun t => t.same == 1 && t.late == 0 && t.longest == []),
  -- `sltu a0, a0, a1` against `li a0, 0`
  ("a difference that the condition rules out",
    claim [0x00b53533#32] [0x00000513#32] [.eq 11 0], fun t => t.same > 1000 && t.late == 0),
  -- nearly all numbers are no such multiples
  ("the lowest bits of a multiple of 2 ^ 20", claim [0x00357513#32] [0x00000513#32] [.multipleOf 10 (2 ^ 20)],
    fun t => t.same > 1000),
  -- `sub a0, a0, a1; snez a0, a0` against `li a0, 1`
  ("two words that are apart do not start at one place", claim [0x40b50533#32, 0x00a03533#32] [0x00100513#32]
    [.apart ⟨10, 0, 4, .read⟩ ⟨11, 0, 4, .read⟩], fun t => t.same > 1000),
  ("a sign extension that a signed range makes needless", claim greaterThanNine extendedFirst [.signed 10 8],
    fun t => t.same > 1000 && t.late == 0),
  -- `slli a0, a0, 16; srai a0, a0, 16` against nothing
  ("a longer signed range", claim [0x01051513#32, 0x41055513#32] [] [.signed 10 16], fun t => t.same > 1000),
  ("a signed range and a multiple", claim greaterThanNine extendedFirst [.signed 10 8, .multipleOf 10 16],
    fun t => t.same > 1000),
  ("a signed range and a limit", claim greaterThanNine extendedFirst [.below 10 100, .signed 10 8],
    fun t => t.same > 100),
  ("a register that may differ", claim [0x00128293#32] [] [] [5], fun t => t.same == 1),
  -- `addi x0, x0, 1`
  ("a write to `x0`", claim [0x00100013#32] [], fun t => t.same == 1),
  ("a product in the other order", claim [0x02b50533#32] [0x02a58533#32], fun t => t.same > 1000),
  -- `div a0, a0, a1` and `divu a0, a0, a1` against `li a0, -1`, and `rem a0, a0, a1` against nothing
  ("a signed division by zero", claim [0x02b54533#32] [0xfff00513#32] [.eq 11 0], fun t => t.same > 1000),
  ("a division by zero", claim [0x02b55533#32] [0xfff00513#32] [.eq 11 0], fun t => t.same > 1000),
  ("a remainder by zero", claim [0x02b56533#32] [] [.eq 11 0], fun t => t.same > 1000),
  -- `div a0, a0, a1` against nothing: the smallest number divided by -1 is itself
  ("the smallest number divided by -1", claim [0x02b54533#32] [] [.eq 10 0x80000000, .eq 11 0xffffffff],
    fun t => t.same > 0),
  -- `ret; addi a0, a0, 1; ret`
  ("code that never runs", claim [ret, 0x00150513#32] [], fun t => t.same == 1),
  -- the first run, and one each that puts the right value into `a0` and `a1` once more
  ("inputs that the conditions rule out", { swapped with assume := [.eq 10 5, .eq 11 7] },
    fun t => 0 < t.same && t.same ≤ 3),
  -- `li ra, 2`, which changes nothing if `ra` holds 2
  ("another return address that is not a multiple of four", claim [0x00200093#32] [],
    fun t => t.same > 0),
  -- `li ra, 2` against `li ra, 6`
  ("two return addresses that are not multiples of four", claim [0x00200093#32] [0x00600093#32],
    fun t => t.same == 0 && t.late == 0),
  ("a return address that is not a multiple of four", misaligned, fun t => t.same > 1000),
  ("a 16-bit branch back and two sums", twoRounds [0x00b50533#32, 0x00b50533#32],
    fun t => t.same > 1000 && t.late == 0),
  ("a loop that only one input leaves", endless, fun t => t.same > 0 && t.late > 0),
  ("a loop with one step too many", oneStepTooMany, fun t => t.same == 0 && t.late > 0),
  -- `li t0, 200; 1: addi t0, t0, -1; bnez t0, 1b` against itself takes more steps than the first, short
  -- search allows
  ("a loop with 402 steps", claim [0x0c800293#32, 0xfff28293#32, 0xfe029ee3#32]
    [0x0c800293#32, 0xfff28293#32, 0xfe029ee3#32], fun t => t.same > 0 && t.late == 0),
  -- `beqz a0, 8; ecall` against itself
  ("an instruction that the model does not cover, but for one input",
    claim [0x00050463#32, 0x00000073#32] [0x00050463#32, 0x00000073#32], fun t => t.same > 0 && t.late > 0),
  ("loops whose rounds depend on the input", rounds, fun t => t.late == 0 &&
    t.longest.any (fun input => input.regs 10#5 &&& 7#32 == 7#32) &&
    t.longest.any (fun input => input.regs 11#5 &&& 15#32 == 15#32))]

/-! ### Made-up code -/

/-- A number below `bound`, from a row of numbers that look random. -/
def pick (bound : Nat) : StateM Nat Nat := do
  modify fun n => (n * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  return (← get) / 2 ^ 33 % bound

/-- `x0`, `t0`, `a0` or `a1`. -/
def pickRegister : StateM Nat RV32.Word := return [0#32, 5#32, 10#32, 11#32][← pick 4]!

/-- The word at `index` in code with so many words before its last `ret`. -/
def pickWord (index length : Nat) : StateM Nat RV32.Word := do
  let a := (← pickRegister) <<< 15
  let b := (← pickRegister) <<< 20
  let d := (← pickRegister) <<< 7
  -- branches and jumps lead to any word, or to where the code ends
  let offset := (BitVec.ofNat 32 (← pick (length + 2)) - BitVec.ofNat 32 index) * 4#32
  let bits (first count place : Nat) : RV32.Word :=
    (offset >>> first &&& (1#32 <<< count) - 1#32) <<< place
  match ← pick 7 with
  | 0 | 1 | 2 =>
    let kind := [0#32, 1#32, 4#32, 5#32, 6#32, 7#32][← pick 6]!
    return bits 12 1 31 ||| bits 5 6 25 ||| b ||| a ||| kind <<< 12 ||| bits 1 4 8 ||| bits 11 1 7 ||| 0x63#32
  | 3 => return bits 20 1 31 ||| bits 1 10 21 ||| bits 11 1 20 ||| bits 12 8 12 ||| 0x6f#32
  | 4 => return (BitVec.ofNat 32 (← pick 5) - 2#32) <<< 20 ||| a ||| d ||| 0x13#32
  | 5 => return b ||| a ||| (BitVec.ofNat 32 (← pick 8)) <<< 12 ||| d ||| 0x33#32
  | _ => return if ← (· == 0) <$> pick 4 then ret else a ||| d ||| 0x13#32

/-- Two pieces of code that differ in at most one word, and an input. -/
def pickCase : StateM Nat (Claim × Input) := do
  let length := 2 + (← pick 7)
  let left ← (List.range length).mapM (pickWord · length)
  let changed ← pick length
  let right := left.set changed (← pickWord changed length)
  let value : StateM Nat RV32.Word := do
    return [0#32, 1#32, 2#32, 3#32, 0x7fffffff#32, 0x80000000#32, 0xffffffff#32][← pick 7]!
  let assume := if (← pick 4) = 0 then [.below 10#5 3#32] else []
  let mayDiffer := if (← pick 2) = 0 then [5#5] else []
  return (claim left right assume mayDiffer,
    { registers := [(1#5, .ofNat 32 (4 * (← pick 100))), (5#5, ← value), (10#5, ← value), (11#5, ← value)] })

/--
The search has its own way to run code, which is fast. `shows` is slow, and a difference that it shows is
proved. Both have to say the same.
-/
def madeUp (count : Nat) : Result := Id.run do
  let mut seed := 1
  let mut results := []
  -- how often both sides return, and how often they then differ
  let mut returned := 0
  let mut differed := 0
  for _ in [:count] do
    let ((c, input), next) := pickCase.run seed
    seed := next
    let ends (code : List RV32.Encoded) := (runFor code [] searchStepLimit 0 input.state).isSome
    let real := shows c input.state searchStepLimit none
    if ends c.left && ends c.right then returned := returned + 1
    if real then differed := differed + 1
    let simplified := Different.simplify c input
    results := check s!"{repr c} with {repr input}: {repr simplified}" (simplified.isSome == real &&
      simplified.all fun simpler => shows c simpler.state searchStepLimit none) :: results
  return .all <| check s!"both sides return {returned} times and differ {differed} times"
    (50 ≤ differed && differed + 50 ≤ returned && returned + 50 ≤ count) :: results

/-- A search for two numbers, of which the second one has to be a multiple of four. -/
def twoNumbers : Search.Question where
  candidates := [1, 2, 3, 4, 5, 6]
  sources := [0, 1]
  ranges := [(0, 2 ^ 32), (1, 2 ^ 32)]
  multipleOf := fun place => if place = 1 then 4 else 1
  outcome := fun _ _ reached => (.nothing, reached)
  steps := fun _ _ => none
  straight := true

def suite : Suite where
  name := "search for differences"
  run _ := do
    let simplified := Different.simplify orAdd
      { registers := [(10#5, 0x7ff#32), (11#5, 0xfff#32), (12#5, 5#32)] }
    let found := different.map fun (label, c) => do
      let some input := (← Different.find c 10000).input | return check s!"{label} is found" false
      IO.FS.withTempDir fun dir => do
        match ← Different.prove (← Workshop.setUp dir c) input 120 with
        | .ok _ => return check label true
        | .error e => return check s!"{label} is proved: {e}" false
    let notFound := same.map fun (label, c, right) => do
      let trials ← Different.find c 300
      -- if there are runs without an end, the input of one of them is there, and it really has none
      let late := match trials.lateInput with
        | none => trials.late == 0
        | some input => trials.late > 0 && [c.left, c.right].any fun code =>
          (runFor code [] searchStepLimit 0 input.state).isNone
      return check s!"{label} is no difference: {repr trials.input}. {Different.text trials} {repr trials.lateInput}"
        (trials.input.isNone && right trials && late)
    let refused := [(orAdd, {}), (misaligned, { registers := [(1#5, 2#32)] })].map fun (c, (input : Input)) => do
      IO.FS.withTempDir fun dir => do
        let answer ← Different.prove (← Workshop.setUp dir c) input 120
        return check s!"{repr input} shows nothing and is not proved" (answer matches .error _)
    -- `beqz a0, 8; li s0, 0` against `li s0, 0`
    let preserved ← Different.find (claim [0x00050463#32, 0x00000413#32] [0x00000413#32]) 1000
    let tried (wanted : Search.Values → Bool) : IO (Option Search.Values) := do
      twoNumbers.search #[0, 0] ((← IO.monoMsNow) + 100) fun values => return wanted values
    let other ← tried fun values => values[1]!.toNat % 4 != 0
    return .all [
      check s!"the search tries only multiples where a number has to be one: {repr other}" other.isNone,
      check "it tries other numbers in the other place" (← tried (· == #[3, 4])).isSome,
      check "a conditional write preserves an initial value" preserved.input.isSome,
      check "a difference in the last step that the limit allows" <|
        (← Different.find lastStep 100).input == some {} &&
          shows lastStep ({} : Input).state searchStepLimit none,
      check "runs without an end are named" <| Different.text { same := 3, late := 2 } ==
        "In 3 trial runs both sides gave the same results, and in 2 a side did not return within 4096 steps.",
      check "runs without an end are not named if there are none" <|
        Different.text { same := 3 } == "In 3 trial runs both sides gave the same results.",
      check "the longer one of two searches counts" <|
        Different.text (({ same := 3, late := 1 } : Search.Trials Input).or { same := 2, late := 4 }) ==
          Different.text { same := 3, late := 4 },
      check "two searches together have the longest runs of both" <|
        (({ longest := ["a", "b"] } : Search.Trials String).or { longest := ["b", "c"] }).longest == ["a", "b", "c"],
      check "two searches together have the input without an end from either one" <|
        [(some "a", none), (none, some "a")].all fun (a, b) =>
          (({ lateInput := a } : Search.Trials String).or { lateInput := b }).lateInput == some "a",
      check "and the one that uses other memory" <| [(some "a", none), (none, some "a")].all fun (a, b) =>
        (({ outsideInput := a } : Search.Trials String).or { outsideInput := b }).outsideInput == some "a",
      madeUp 800,
      ← sideBySide (refused ++ found ++ notFound),
      check s!"an input is made simpler: {repr simplified}"
        (simplified == some { registers := [(10#5, 1#32), (11#5, 1#32)] }),
      check "an input gets a return address that is a multiple of four"
        (Different.simplify orAdd { registers := [(1#5, 7#32), (10#5, 1#32), (11#5, 1#32)] } ==
          some { registers := [(10#5, 1#32), (11#5, 1#32)] }),
      check "an input that shows nothing is not made simpler" <|
        (Different.simplify orAdd { registers := [(10#5, 1#32), (11#5, 2#32)] }).isNone &&
          (Different.simplify misaligned { registers := [(1#5, 2#32)] }).isNone]

end Tests.Different
