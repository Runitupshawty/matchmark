/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.Equivalent
import Tests.Samples

/-! Checks the search for a proof that both pieces of code do the same, and how it ends. -/

namespace Tests.Equivalent

open Matchmark Matchmark.Prove Samples

-- Shift clauses must be available to the SAT proof search.
example : (Sat.opFamilies .sll 0 1 2).isSome = true := by decide
example : (Sat.opFamilies .srl 0 1 2).isSome = true := by decide
example : (Sat.opFamilies .sra 0 1 2).isSome = true := by decide
example : ([.sll, .srl, .sra] : List RV32.Op).all (Sat.immFamilies · 0 1 2 7#32 |>.isSome) = true := by decide

-- A cached calculation changes only the destination row and the reserved row count.
def cached : Sat.State :=
  { row := .of (List.range 32), next := 32, families := [], known := [],
    results := Sat.Index.empty.add (.operation .xor 10 11 29) (10 + 11), sums := Sat.Total.learn .empty 30 7 }

example : (Sat.step cached (.reg .xor 12#5 11#5 10#5)).map (·.row 12) = some 29 := by decide +kernel
example : (Sat.step cached (.reg .xor 12#5 11#5 10#5)).map (·.families.isEmpty) = some true := by
  decide +kernel
example : (Sat.step cached (.lui 12#5 7#32)).map (·.row 12) = some 30 := by decide +kernel
example : (Sat.step cached (.reg .or 12#5 11#5 10#5)).map (·.row 12) = some 32 := by decide

-- Repeating sums and shifts exercises reuse through both runs of a longer claim.
def longCode : List RV32.Word :=
  (List.replicate 100 [0x00b50533#32, 0x00151513#32]).flatten

/--
`bne a0, a1, 1f; add a0, a0, a2; xori a0, a0, 5; j 2f; 1: sub a0, a1, a2; xori a0, a0, 5; 2: addi a0, a0, 7`
against the same with `beq` and the two parts in the other order. The last instruction of the second part on
the right side is given. It runs only if `a0` is equal to `a1`.
-/
def otherOrder (last : RV32.Word) : Claim := claim
  [0x00b51863#32, 0x00c50533#32, 0x00554513#32, 0x00c0006f#32, 0x40c58533#32, 0x00554513#32, 0x00750513#32]
  [0x00b50863#32, 0x40c58533#32, 0x00554513#32, 0x00c0006f#32, 0x00c50533#32, last, 0x00750513#32]

/-- `mv a0, a2`, once behind the branch `skip` over it, and once behind the branch `take` to it. -/
def opposite (skip take : RV32.Word) : Claim :=
  claim [skip, 0x00060513#32] [take, 0x0080006f#32, 0x00060513#32]

/-- `bltu a0, a1, 1f; li a0, 0; 1: ret`. It leaves `a0` alone if the branch is taken. -/
def limited : List RV32.Word := [0x00b56463#32, 0x00000513#32]

/-- `bgeu a0, a1, .+16; addi a0, a0, 1; ret`. The branch leads out of the code. -/
def wayOut : List RV32.Word := [0x00b57863#32, 0x00150513#32]

/--
`if (a0 < a1 + k) a0 += a2; else a0 ^= a3;` for `k` from 0 to 4. With `turned`, every condition is turned
around, and the two parts are in the other order.
-/
def fiveIfs (turned : Bool) : List RV32.Word := (List.range 5).flatMap fun k =>
  -- `addi t0, a1, k`
  (0x00058293#32 ||| BitVec.ofNat 32 k <<< 20) ::
    if turned then
      -- `bltu a0, t0, 1f; xor a0, a0, a3; j 2f; 1: add a0, a0, a2; 2:`
      [0x00556663#32, 0x00d54533#32, 0x0080006f#32, 0x00c50533#32]
    else
      -- `bgeu a0, t0, 1f; add a0, a0, a2; j 2f; 1: xor a0, a0, a3; 2:`
      [0x00557663#32, 0x00c50533#32, 0x0080006f#32, 0x00d54533#32]

/-- Claims in which the right side calculates and decides only what the left side does too. -/
def nothingNew : List (String × Claim) := [
  ("xor a register with itself", claim [0x00a54533#32] [0x00000513#32]),
  ("200 identical sums and shifts", claim longCode longCode),
  ("five `if`s twice", claim (fiveIfs false) (fiveIfs false)),
  ("five `if`s turned around", claim (fiveIfs false) (fiveIfs true)),
  -- `lui t0, 0x12345; addi t0, t0, 0x678; add a0, a0, t0` against the same with `ori`
  ("a number calculated in two ways", claim [0x123452b7#32, 0x67828293#32, 0x00550533#32]
    [0x123452b7#32, 0x6782e293#32, 0x00550533#32]),
  -- `mv t0, a0; mv a0, a1; mv a1, t0` and the same with `t1`
  ("a swap through another register",
    claim [0x00050293#32, 0x00058513#32, 0x00028593#32] [0x00050313#32, 0x00058513#32, 0x00030593#32]
      [] [5#5, 6#5]),
  -- `add a0, a0, a1` against `addi a0, a0, 7`
  ("a condition that says a number", claim [0x00b50533#32] [0x00750513#32] [.eq 11#5 7#32]),
  -- `addi sp, sp, -32; addi sp, sp, 32` against nothing
  ("`sp` down and up again", claim [0xfe010113#32, 0x02010113#32] []),
  -- `addi a1, a0, 40; 1: addi a0, a0, 4; bne a0, a1, 1b` against `addi a0, a0, 40`
  ("a pointer in a loop", claim [0x02850593#32, 0x00450513#32, 0xfeb51ee3#32] [0x02850513#32] [] [11#5]),
  -- the same behind `add a0, a0, a2`
  ("a pointer in a loop from the sum of two numbers",
    claim [0x00c50533#32, 0x02850593#32, 0x00450513#32, 0xfeb51ee3#32] [0x00c50533#32, 0x02850513#32] [] [11#5]),
  -- `add a0, a0, a1; add a0, a0, a2` against `add t0, a2, a1; add a0, t0, a0`
  ("three numbers added up in another order", claim [0x00b50533#32, 0x00c50533#32] [0x00b602b3#32, 0x00a28533#32]
    [] [5#5]),
  -- `slli a0, a0, 3` against `add a0, a0, a0` three times
  ("eight times a number", claim [0x00351513#32] [0x00a50533#32, 0x00a50533#32, 0x00a50533#32])]

/--
A loop that adds `a0` to `a2` for `a1` rounds, against three additions. A condition says that there are three
rounds: `1: add a2, a2, a0; addi a1, a1, -1; bnez a1, 1b` and `add a2, a2, a0` three times, then `li a1, 0`.
-/
def threeRounds : Claim := claim [0x00a60633#32, 0xfff58593#32, 0xfe059ce3#32]
  [0x00a60633#32, 0x00a60633#32, 0x00a60633#32, 0x00000593#32] [.eq 11#5 3#32]

/--
Adds `a0` to `a1` one by one, for `a0` below 8: `1: beqz a0, 2f; addi a0, a0, -1; addi a1, a1, 1; j 1b; 2:`,
against code without a loop.
-/
def oneByOne (right : List RV32.Word) : Claim :=
  claim [0x00050863#32, 0xfff50513#32, 0x00158593#32, 0xff5ff06f#32] right [.below 10#5 8#32] [5#5]

/-- `add a1, a1, a0; li a0, 0` -/
def allAtOnce : Claim := oneByOne [0x00a585b3#32, 0x00000513#32]

/--
Counts the one bits of `a0`, which is below 16, in `a1`. The left side looks at one bit in each round, with an
`if`: `li a1, 0; 1: andi t0, a0, 1; beqz t0, 2f; addi a1, a1, 1; 2: srli a0, a0, 1; bnez a0, 1b`. The right
side takes one bit away in each round:
`li a1, 0; 1: beqz a0, 2f; addi t0, a0, -1; and a0, a0, t0; addi a1, a1, 1; j 1b; 2:`.
-/
def twoCounts : Claim := claim
  [0x00000593#32, 0x00157293#32, 0x00028463#32, 0x00158593#32, 0x00155513#32, 0xfe0518e3#32]
  [0x00000593#32, 0x00050a63#32, 0xfff50293#32, 0x00557533#32, 0x00158593#32, 0xff1ff06f#32]
  [.below 10#5 16#32] [5#5]

/--
Adds the product of `a0` and `a1`, both below 3, to `a2`. The left side has a loop in a loop:
`1: beqz a0, 4f; mv t0, a1; 2: beqz t0, 3f; addi a2, a2, 1; addi t0, t0, -1; j 2b; 3: addi a0, a0, -1; j 1b; 4:`.
The right side has one: `1: beqz a0, 2f; add a2, a2, a1; addi a0, a0, -1; j 1b; 2:`.
-/
def product : Claim := claim
  [0x02050063#32, 0x00058293#32, 0x00028863#32, 0x00160613#32,
    0xfff28293#32, 0xff5ff06f#32, 0xfff50513#32, 0xfe5ff06f#32]
  [0x00050863#32, 0x00b60633#32, 0xfff50513#32, 0xff5ff06f#32]
  [.below 10#5 3#32, .below 11#5 3#32] [5#5]

/--
Two branches go back to the start of this loop, which counts the even numbers from 0 to `a0 & 7` in `a1`:
`andi a0, a0, 7; addi a0, a0, 1; 1: addi a0, a0, -1; andi t0, a0, 1; bnez t0, 1b; addi a1, a1, 1; bnez a0, 1b`.
The right side is `andi t0, a0, 7; addi t0, t0, 2; srli t0, t0, 1; add a1, a1, t0; li a0, 0`.
-/
def evenNumbers : Claim := claim
  [0x00757513#32, 0x00150513#32, 0xfff50513#32, 0x00157293#32,
    0xfe029ce3#32, 0x00158593#32, 0xfe0518e3#32]
  [0x00757293#32, 0x00228293#32, 0x0012d293#32, 0x005585b3#32,
    0x00000513#32]
  [] [5#5]

def withBranches : List (String × Claim) := [
  -- `bgez a0, 1f; neg a0, a0; 1: ret`
  ("an absolute value with a branch",
    { absolute with left := [0x00055463#32, 0x40a00533#32, ret], mayDiffer := [5#5] }),
  ("the parts of an `if` in the other order", otherOrder 0x00554513#32),
  -- `bltu a0, a1, 1f; mv a0, a1; ret; 1: slli a0, a0, 3; ret` against the same with `j 2f` for the first `ret`
  ("two `ret`s against one", claim [0x00b56663#32, 0x00058513#32, ret, 0x00351513#32]
    [0x00b56663#32, 0x00058513#32, 0x0080006f#32, 0x00351513#32]),
  ("`beq` against `bne`", opposite 0x00b50463#32 0x00b51463#32),
  ("`blt` against `bge`", opposite 0x00b54463#32 0x00b55463#32),
  ("`bltu` against `bgeu`", opposite 0x00b56463#32 0x00b57463#32),
  -- `beqz a1, 1f; addi a0, a0, 1; 1: beqz a2, 2f; addi a0, a0, 2; 2: ret`, and the second `if` first
  ("two `if`s in the other order", claim [0x00058463#32, 0x00150513#32, 0x00060463#32, 0x00250513#32]
    [0x00060463#32, 0x00250513#32, 0x00058463#32, 0x00150513#32]),
  ("a branch that is always taken", claim limited [] [.below 10#5 100#32, .eq 11#5 100#32]),
  ("a branch out of the code that no input takes", claim wayOut [0x00150513#32]
    [.below 10#5 100#32, .eq 11#5 100#32]),
  ("a branch out of the code on both sides", claim wayOut wayOut [.below 10#5 100#32, .eq 11#5 100#32]),
  -- `j 2f; 1: addi a0, a0, 1; ret; 2: bltu a0, a1, 1b`
  ("a last branch that every input takes",
    { claim [0x00150513#32] [] [.below 10#5 100#32, .eq 11#5 100#32] with
      right := [0x00c0006f#32, 0x00150513#32, ret, 0xfeb56ce3#32] })]

/--
`andi a1, a1, 7; addi a1, a1, 1; 1: addi a0, a0, 3; addi a1, a1, -1; bnez a1, 1b`, so one to eight rounds,
against the same with one round less if there are eight: before the loop it also has
`sltiu t0, a1, 8; xori t0, t0, 1; sub a1, a1, t0`
-/
def lastRound : Claim := claim
  [0x0075f593#32, 0x00158593#32, 0x00350513#32, 0xfff58593#32, 0xfe059ce3#32]
  [0x0075f593#32, 0x00158593#32, 0x0085b293#32, 0x0012c293#32, 0x405585b3#32,
    0x00350513#32, 0xfff58593#32, 0xfe059ce3#32] [] [5#5]

/-- `li t0, 4; li a1, 0; 1: andi t1, a0, 1; add a1, a1, t1; srli a0, a0, 1; addi t0, t0, -1; bnez t0, 1b`:
the number of one bits among the lowest four bits of `a0` -/
def fourBits : List RV32.Word := [0x00400293#32, 0x00000593#32, 0x00157313#32, 0x006585b3#32, 0x00155513#32,
  0xfff28293#32, 0xfe0298e3#32]

/--
A loop with one to four rounds against no loop:
`andi a1, a1, 3; addi a1, a1, 1; li a2, 0; 1: add a2, a2, a0; addi a1, a1, -1; bnez a1, 1b; mv a0, a2`
against `andi a1, a1, 3; mv a2, a0`, then three times `beqz a1, 1f; add a2, a2, a0` with `addi a1, a1, -1` in
between, and `1: li a1, 0; mv a0, a2`.
-/
def upToFour : Claim := claim
  [0x0035f593#32, 0x00158593#32, 0x00000613#32, 0x00a60633#32, 0xfff58593#32, 0xfe059ce3#32, 0x00060513#32]
  [0x0035f593#32, 0x00050613#32, 0x02058063#32, 0x00a60633#32, 0xfff58593#32, 0x00058a63#32, 0x00a60633#32,
    0xfff58593#32, 0x00058463#32, 0x00a60633#32, 0x00000593#32, 0x00060513#32]

/-- The claim, only for inputs with two words at `a3` and at `a4` that are apart. -/
def wordsApart (c : Claim) : Claim :=
  { c with assume := .apart ⟨13#5, 0#32, 4, .read⟩ ⟨14#5, 0#32, 4, .read⟩ :: c.assume }

/-- Loops in which the input decides about the number of rounds, or the way through a round. -/
def withLoops : List (String × Claim) := [
  ("one to four rounds against no loop", upToFour),
  -- the solver does not know the condition, so the inputs that it names have to change
  ("one to four rounds, and two words that are apart", wordsApart upToFour),
  -- `li t0, 2; 1: andi t1, a1, 1; addi t1, t1, 1; 2: add a0, a0, a2; addi t1, t1, -1; bnez t1, 2b;`
  -- `addi t0, t0, -1; bnez t0, 1b` against the same with `t0` going up to `t2` and `bgez t1, 2b`
  ("a loop in a loop",
    claim [0x00200293#32, 0x0015f313#32, 0x00130313#32, 0x00c50533#32, 0xfff30313#32, 0xfe031ce3#32,
      0xfff28293#32, 0xfe0294e3#32]
    [0x00000293#32, 0x00200393#32, 0x0015f313#32, 0x00c50533#32, 0xfff30313#32, 0xfe035ce3#32, 0x00128293#32,
      0xfe7296e3#32] [] [5#5, 6#5, 7#5]),
  -- `andi t0, a1, 3; 1: beqz t0, 2f; add a0, a0, a2; addi t0, t0, -1; j 1b;`
  -- `2: andi t0, a1, 1; 3: beqz t0, 4f; xor a0, a0, a3; addi t0, t0, -1; j 3b; 4:`
  -- against the same with the branch back at the end of each round
  ("two loops one after the other",
    claim [0x0035f293#32, 0x00028863#32, 0x00c50533#32, 0xfff28293#32, 0xff5ff06f#32, 0x0015f293#32,
      0x00028863#32, 0x00d54533#32, 0xfff28293#32, 0xff5ff06f#32]
    [0x0035f293#32, 0x00028863#32, 0x00c50533#32, 0xfff28293#32, 0xfe029ce3#32, 0x0015f293#32, 0x00028863#32,
      0x00d54533#32, 0xfff28293#32, 0xfe029ce3#32]),
  -- `fourBits` with `beqz t1, 2f; addi a1, a1, 1; 2:` in place of `add a1, a1, t1`
  ("an `if` in a loop",
    claim [0x00400293#32, 0x00000593#32, 0x00157313#32, 0x00030463#32, 0x00158593#32, 0x00155513#32,
      0xfff28293#32, 0xfe0296e3#32] fourBits),
  -- `li a1, 0; 1: beqz a0, 2f; addi t0, a0, -1; and a0, a0, t0; addi a1, a1, 1; j 1b; 2:`
  ("a loop that ends when no bit is left",
    claim [0x00000593#32, 0x00050a63#32, 0xfff50293#32, 0x00557533#32, 0x00158593#32, 0xff1ff06f#32] fourBits
      [.below 10#5 16#32] [5#5, 6#5]),
  ("a loop against a sum", allAtOnce),
  ("two loops that do not have the same rounds", twoCounts),
  ("two loops in each other against one", product),
  ("a loop with two ways back", evenNumbers),
  -- `bltu a0, a1, 1f`, then `ecall` or `2: j 2b`, and `1:`
  ("an unknown instruction where no input gets to",
    claim [0x00b56463#32, 0x00000073#32] [] [.below 10#5 100#32, .eq 11#5 100#32]),
  -- `bltu a0, a1, 1f; mul a0, a0, a1; 1:`
  ("a multiplication where no input gets to",
    claim [0x00b56463#32, 0x02b50533#32] [] [.below 10#5 100#32, .eq 11#5 100#32]),
  ("a loop without an end where no input gets to",
    claim [0x00b56463#32, 0x0000006f#32] [] [.below 10#5 100#32, .eq 11#5 100#32]),
  -- `bltu a0, a1, 1f; lw a0, 0(a0); 1:`
  ("a load where no input gets to, in memory that the claim names",
    withMemory (claim [0x00b56463#32, 0x00052503#32] [] [.below 10#5 100#32, .eq 11#5 100#32]))]

/-- Claims about code that also has 16-bit instructions. -/
def mixed : List (String × Claim) := [
  -- `c.add a0, a1; c.jr ra` against `add a0, a1, a0; ret`
  ("a 16-bit sum", { swapped with left := [0x952e#16, 0x8082#16] }),
  -- `beqz a0, 1f; addi a0, a0, 1; 1: add a0, a0, a1`, each instruction once in each size
  ("a 16-bit branch over a 16-bit instruction", claim [0xc111#16, 0x0505#16, 0x952e#16]
    [0x00050463#32, 0x00150513#32, 0x00b50533#32]),
  ("a 16-bit branch over a 32-bit instruction", claim [0xc119#16, 0x00150513#32, 0x952e#16]
    [0x00050463#32, 0x00150513#32, 0x00b50533#32]),
  -- `bnez a0, 1f; j 2f; 1: addi a0, a0, 1; 2: add a0, a0, a1`
  ("a 16-bit jump", claim [0xe111#16, 0xa011#16, 0x0505#16, 0x952e#16]
    [0x00050463#32, 0x00150513#32, 0x00b50533#32]),
  -- the claims in `mixedRefuted` with the right result
  ("a 16-bit jump over one instruction", claim [0xa011#16, 0x0505#16, 0x0509#16] [0x00250513#32]),
  ("a 32-bit jump over two instructions", claim [0x0080006f#32, 0x0505#16, 0x0505#16, 0x0509#16]
    [0x00250513#32]),
  -- `slli a0, a0, 3` and `sub a0, a0, a1`
  ("a 16-bit shift and subtraction", claim [0x050e#16, 0x8d0d#16] [0x00351513#32, 0x40b50533#32])]

/-- These hold only if a place in the code is counted in instructions of one size, or in halfwords. -/
def mixedRefuted : List (String × Claim) := [
  -- `j .+4; addi a0, a0, 1; addi a0, a0, 2` with 16-bit instructions leaves out one of them
  ("a 16-bit jump that leaves out nothing", claim [0xa011#16, 0x0505#16, 0x0509#16] [0x00350513#32]),
  ("a 16-bit jump that leaves out two instructions", claim [0xa011#16, 0x0505#16, 0x0509#16] []),
  -- `j .+8; addi a0, a0, 1; addi a0, a0, 1; addi a0, a0, 2`, where only the jump has 32 bits
  ("a 32-bit jump that leaves out one instruction",
    claim [0x0080006f#32, 0x0505#16, 0x0505#16, 0x0509#16] [0x00350513#32])]

/-- `slti a0, a0, 10; xori a0, a0, 1`, which is `x > 9`. -/
def aboveNine : List RV32.Word := [0x00a52513#32, 0x00154513#32]

/-- The same behind a sign extension of the lowest byte or halfword: `slli a0, a0, n; srai a0, a0, n`. -/
def extended (bytes : Bool) : List RV32.Word :=
  (if bytes then [0x01851513#32, 0x41855513#32] else [0x01051513#32, 0x41055513#32]) ++ aboveNine

/--
`a0` against a number, by `slti a0, a0, number` or, for a number of more than twelve bits, by `lui t0; addi t0;
slt a0, a0, t0`. The other side is `li a0, result`.
-/
def signedEnds (bits : Nat) : List (String × List RV32.Word × RV32.Word) :=
  let constant (result : Bool) : RV32.Word := if result then 0x00100513#32 else 0x00000513#32
  if bits = 8 then
    [("x < -128", [0xf8052513#32], constant false), ("x < 128", [0x08052513#32], constant true),
     ("x < -127", [0xf8152513#32], constant false), ("x < 127", [0x07f52513#32], constant true)]
  else
    let below (upper add : RV32.Word) : List RV32.Word := [upper, add, 0x00552533#32]
    [("x < -32768", below 0xffff82b7#32 0x00028293#32, constant false),
     ("x < 32768", below 0x000082b7#32 0x00028293#32, constant true),
     ("x < -32767", below 0xffff82b7#32 0x00128293#32, constant false),
     ("x < 32767", below 0x000082b7#32 0xfff28293#32, constant true)]

/-- The first two comparisons of each width always give the same, and the last two do not. -/
def rangeEnds (holds : Bool) : List (String × Claim) :=
  [8, 16].flatMap fun bits =>
    let cases := signedEnds bits
    (if holds then cases.take 2 else cases.drop 2).map fun (name, code, result) =>
      (s!"{name} in {bits} bits", claim code [result] [.signed 10#5 bits] [5#5])

def proved : List (String × Claim) := [
  ("a byte with its sign", claim aboveNine (extended true) [.signed 10#5 8]),
  ("a halfword with its sign", claim aboveNine (extended false) [.signed 10#5 16]),
  ("a byte that is also a halfword", claim aboveNine (extended true) [.signed 10#5 16, .signed 10#5 8]),
  ("a signed range and the lowest number in it",
    claim aboveNine (extended true) [.signed 10#5 8, .eq 10#5 0xffffff80]),
  ("a signed range and the highest number in it",
    claim aboveNine (extended true) [.signed 10#5 8, .eq 10#5 127]),
  ("a signed range and a limit", claim aboveNine (extended true) [.signed 10#5 8, .below 10#5 100]),
  ("a signed range and a multiple", claim aboveNine (extended true) [.signed 10#5 8, .multipleOf 10#5 16]),
  -- only zero is left
  ("a signed range and a multiple that leaves one number",
    claim aboveNine [0x00000513#32] [.signed 10#5 8, .multipleOf 10#5 256]),
  ("swapped xor", claim [0x00b54533#32] [0x00a5c533#32]),
  ("swapped and", claim [0x00b57533#32] [0x00a5f533#32]),
  ("swapped or", claim [0x00b56533#32] [0x00a5e533#32]),
  ("comparison under a limit", withinLimit),
  ("limit excludes the boundary", claim [0x06453513#32] [0x00100513#32] [.below 10#5 100#32]),
  ("two limits", claim [0x06453513#32, 0x00a5b593#32] [0x00100513#32, 0x00100593#32]
    [.below 10#5 100#32, .below 11#5 10#32]),
  ("limit and fixed value", claim [0x06453513#32, 0x00a5b593#32] [0x00100513#32, 0x00100593#32]
    [.below 10#5 100#32, .eq 11#5 7#32]),
  -- `andi a0, a0, 3` and `slli a0, a0, 1` against `li a0, 0`
  ("the lowest bits of a multiple of four", claim [0x00357513#32] [0x00000513#32] [.multipleOf 10#5 4]),
  ("twice a multiple of 2 ^ 31", claim [0x00151513#32] [0x00000513#32] [.multipleOf 10#5 0x80000000]),
  ("the absolute value", absolute),
  ("the larger of two numbers", larger),
  ("signed comparison with constant", claim [0x00b52533#32] [0x00752513#32] [.eq 11#5 7#32]),
  ("unsigned comparison with constant", claim [0x00b53533#32] [0x00753513#32] [.eq 11#5 7#32]),
  ("signed comparison of equal values", claim [0x00a52533#32] [0x00000513#32]),
  ("unsigned comparison of equal values", claim [0x00a53533#32] [0x00000513#32]),
  ("signed comparison by flipping sign bits", claim [0x00b52533#32]
    [0x800002b7#32, 0x00554333#32, 0x0055c3b3#32, 0x00733533#32] [] [5#5, 6#5, 7#5]),
  -- The three operations, with the amount supplied in a register or in the instruction.
  ("left shift by three", claim [0x00b51533#32] [0x00351513#32] [.eq 11#5 3#32]),
  ("logical right shift by three", claim [0x00b55533#32] [0x00355513#32] [.eq 11#5 3#32]),
  ("arithmetic right shift by three", claim [0x40b55533#32] [0x40355513#32] [.eq 11#5 3#32]),
  ("left shift by zero", claim [0x00b51533#32] [0x00051513#32] [.eq 11#5 0#32]),
  ("logical right shift by zero", claim [0x00b55533#32] [0x00055513#32] [.eq 11#5 0#32]),
  ("arithmetic right shift by zero", claim [0x40b55533#32] [0x40055513#32] [.eq 11#5 0#32]),
  ("left shift by 31", claim [0x00b51533#32] [0x01f51513#32] [.eq 11#5 31#32]),
  ("logical right shift by 31", claim [0x00b55533#32] [0x01f55513#32] [.eq 11#5 31#32]),
  ("arithmetic right shift by 31", claim [0x40b55533#32] [0x41f55513#32] [.eq 11#5 31#32]),
  ("left shift by 63 wraps to 31", claim [0x00b51533#32] [0x01f51513#32] [.eq 11#5 63#32]),
  ("logical right shift by 63 wraps to 31", claim [0x00b55533#32] [0x01f55513#32] [.eq 11#5 63#32]),
  ("arithmetic right shift by 63 wraps to 31", claim [0x40b55533#32] [0x41f55513#32] [.eq 11#5 63#32]),
  ("logical right shift ignores high amount bits", claim [0x00b55533#32]
    [0x02058293#32, 0x00555533#32] [] [5#5]),
  ("arithmetic right shift ignores high amount bits", claim [0x40b55533#32]
    [0x02058293#32, 0x40555533#32] [] [5#5]),
  -- `sll a0, a0, a1` against adding 32 to the shift amount first.
  ("left shift ignores high amount bits", claim [0x00b51533#32]
    [0x02058293#32, 0x00551533#32] [] [5#5]),
  ("addition in the other order", swapped),
  ("a claim that names memory", withMemory swapped),
  -- `li t0, 1`
  ("a register that may differ", claim [0x00100293#32] [] [] [5#5]),
  -- `neg a0, a0` against `not a0, a0; addi a0, a0, 1`
  ("two ways to negate", claim [0x40a00533#32] [0xfff54513#32, 0x00150513#32]),
  -- `addi x0, x0, 1`
  ("a write to `x0`", claim [0x00100013#32] []),
  -- `neg t0, a0; and a0, a0, t0` against `addi t0, a0, -1; not t0, t0; and a0, a0, t0`
  ("the lowest bit", claim [0x40a002b3#32, 0x00557533#32]
    [0xfff50293#32, 0xfff2c293#32, 0x00557533#32] [] [5#5]),
  -- `or a0, a0, a1` against `xor t0, a0, a1; and t1, a0, a1; add a0, t0, t1`
  ("a sum without a carry", claim [0x00b56533#32]
    [0x00b542b3#32, 0x00b57333#32, 0x00628533#32] [] [5#5, 6#5]),
  -- `lui t0, 0x80000; xor a0, a0, t0` against `lui t0, 0x80000; add a0, a0, t0`
  ("a sum in the highest bit", claim [0x800002b7#32, 0x00554533#32]
    [0x800002b7#32, 0x00550533#32]),
  -- `slli a0, a0, 3; add a0, a0, a1` against `slli a0, a0, 3; add a0, a1, a0`
  ("a sum after a shift", claim [0x00351513#32, 0x00b50533#32] [0x00351513#32, 0x00a58533#32]),
  -- what comes after the first `ret` never runs: `addi a0, a0, 1; ret`, and a word that is no
  -- instruction
  ("code behind a `ret`", { swapped with left := swapped.left ++ [0x00150513#32, ret, 0#32] })]

/--
`li a0, -20; li a1, -6` and then each of the instructions that multiply or divide, against its result. Both
numbers are the same in every run, so nothing is left for the solver.
-/
def constants : List (String × Claim) :=
  -- 120, 0, -20, -26, 3, 0, -2 and -20
  [0x07800513#32, 0x00000513#32, 0xfec00513#32, 0xfe600513#32, 0x00300513#32, 0x00000513#32, 0xffe00513#32,
    0xfec00513#32].zipIdx.map fun (result, funct3) =>
    let w : RV32.Word := .ofNat 32 (0x02b50533 + funct3 * 4096)
    (s!"{w.toHex} of -20 and -6", claim [0xfec00513#32, 0xffa00593#32, w] [result, 0xffa00593#32])

/-- `mul a0, a0, a1` and the seven other instructions, against themselves -/
def sameProducts : List (String × Claim) := (List.range 8).map fun funct3 =>
  let w : RV32.Word := .ofNat 32 (0x02b50533 + funct3 * 4096)
  (s!"{w.toHex} against itself", claim [w] [w])

/-- Products, quotients and remainders of numbers that the solver knows nothing about, and of constants -/
def withProducts : List (String × Claim) := [
  -- `mul a0, a0, a1; add a0, a0, a2` against `mul a0, a1, a0; add a0, a2, a0`
  ("a product in the other order, and a sum", claim [0x02b50533#32, 0x00c50533#32] [0x02a58533#32, 0x00a60533#32]),
  ("`mulh` in the other order", claim [0x02b51533#32] [0x02a59533#32]),
  ("`mulhu` in the other order", claim [0x02b53533#32] [0x02a5b533#32]),
  -- `mul a2, a0, a1; sub a0, a0, a1` against the same in the other order, with another register between
  ("other code around a product", claim [0x02b50633#32, 0x40b50533#32]
    [0x40b506b3#32, 0x02a58633#32, 0x00068513#32] (mayDiffer := [13#5])),
  -- `beqz a0, 1f; mul a0, a0, a1; 1:`
  ("a product on one of two ways", claim [0x00050463#32, 0x02b50533#32] [0x00050463#32, 0x02a58533#32]),
  -- `li a1, 10; mul a0, a0, a1` against `slli a1, a0, 3; slli a0, a0, 1; add a0, a0, a1`
  ("ten times a number", claim [0x00a00593#32, 0x02b50533#32] [0x00351593#32, 0x00151513#32, 0x00b50533#32]
    (mayDiffer := [11#5])),
  ("a number times ten", claim [0x00a00593#32, 0x02a58533#32] [0x00351593#32, 0x00151513#32, 0x00b50533#32]
    (mayDiffer := [11#5])),
  -- `li a1, -1; mul a0, a0, a1` against `neg a0, a0`
  ("a product with -1", claim [0xfff00593#32, 0x02b50533#32] [0xfff00593#32, 0x40a00533#32]),
  -- `li a1, 8`, and an instruction for `a0` and `a1` against `slli a0, a0, 3`, `srli a0, a0, 3` or `andi a0, a0, 7`
  ("a product with 8", claim [0x00800593#32, 0x02b50533#32] [0x00800593#32, 0x00351513#32]),
  ("8 times a number", claim [0x00800593#32, 0x02a58533#32] [0x00800593#32, 0x00351513#32]),
  ("an eighth", claim [0x00800593#32, 0x02b55533#32] [0x00800593#32, 0x00355513#32]),
  ("what a division by 8 leaves over", claim [0x00800593#32, 0x02b57533#32] [0x00800593#32, 0x00757513#32]),
  -- `li a1, 1`
  ("a division by 1", claim [0x00100593#32, 0x02b55533#32] [0x00100593#32]),
  ("what a division by 1 leaves over", claim [0x00100593#32, 0x02b57533#32] [0x00100593#32, 0x00000513#32]),
  -- `li a1, 0`
  ("a product with 0", claim [0x00000593#32, 0x02b50533#32] [0x00000593#32, 0x00000513#32]),
  -- `lui a1, 0x80000`, and `slli a0, a0, 31`, `srli a0, a0, 31` or `slli a0, a0, 1; srli a0, a0, 1`
  ("a product with 2 ^ 31", claim [0x800005b7#32, 0x02b50533#32] [0x800005b7#32, 0x01f51513#32]),
  ("a division by 2 ^ 31", claim [0x800005b7#32, 0x02b55533#32] [0x800005b7#32, 0x01f55513#32]),
  ("what a division by 2 ^ 31 leaves over", claim [0x800005b7#32, 0x02b57533#32]
    [0x800005b7#32, 0x00151513#32, 0x00155513#32])]

/-- Products, quotients and remainders that are not the same -/
def otherProducts : List (String × Claim) := [
  ("`mulhsu` in the other order", claim [0x02b52533#32] [0x02a5a533#32]),
  ("`div` in the other order", claim [0x02b54533#32] [0x02a5c533#32]),
  ("`rem` in the other order", claim [0x02b56533#32] [0x02a5e533#32]),
  ("`div` against `divu`", claim [0x02b54533#32] [0x02b55533#32]),
  ("`rem` against `remu`", claim [0x02b56533#32] [0x02b57533#32]),
  ("`mulh` against `mulhu`", claim [0x02b51533#32] [0x02b53533#32]),
  ("`mul` against `mulhu`", claim [0x02b50533#32] [0x02b53533#32]),
  -- `mul a0, a0, a2`
  ("two different products", claim [0x02b50533#32] [0x02c50533#32]),
  -- `li a1, 8; div a0, a0, a1` against `srli a0, a0, 3`
  ("a signed division by 8 and a shift", claim [0x00800593#32, 0x02b54533#32] [0x00800593#32, 0x00355513#32]),
  -- `srli a0, a0, 2`, `slli a0, a0, 2` and `andi a0, a0, 3`
  ("an eighth and a quarter", claim [0x00800593#32, 0x02b55533#32] [0x00800593#32, 0x00255513#32]),
  ("8 times a number and 4 times", claim [0x00800593#32, 0x02b50533#32] [0x00800593#32, 0x00251513#32]),
  ("what a division by 8 leaves over, and one by 4", claim [0x00800593#32, 0x02b57533#32]
    [0x00800593#32, 0x00357513#32]),
  -- `li a1, 12; mul a0, a0, a1` against the code for 10
  ("12 times a number and 10 times", claim [0x00c00593#32, 0x02b50533#32]
    [0x00351593#32, 0x00151513#32, 0x00b50533#32] (mayDiffer := [11#5])),
  -- `li a1, 0; divu a0, a0, a1` against `li a0, 0`, and `remu` against the same
  ("a division by 0 and 0", claim [0x00000593#32, 0x02b55533#32] [0x00000593#32, 0x00000513#32]),
  ("what a division by 0 leaves over, and 0", claim [0x00000593#32, 0x02b57533#32] [0x00000593#32, 0x00000513#32])]

/-- Products that are the same, but not for the solver -/
def unclearProducts : List (String × Claim) := [
  -- `add a0, a0, a1; mul a0, a0, a2` against `mul a0, a0, a2; mul a3, a1, a2; add a0, a0, a3`
  ("a product of a sum and a sum of products", claim [0x00b50533#32, 0x02c50533#32]
    [0x02c50533#32, 0x02c586b3#32, 0x00d50533#32] (mayDiffer := [13#5])),
  -- `mul a0, a0, a1; mul a0, a0, a2` against `mul a3, a1, a2; mul a0, a0, a3`
  ("a product of three numbers", claim [0x02b50533#32, 0x02c50533#32] [0x02c586b3#32, 0x02d50533#32]
    (mayDiffer := [13#5])),
  -- `mul a0, a0, a1; andi a0, a0, 1` against `and a0, a0, a1; andi a0, a0, 1`
  ("the lowest bit of a product", claim [0x02b50533#32, 0x00157513#32] [0x00b57533#32, 0x00157513#32])]

/-- Claims that do not hold. The solver has to name an input that shows it. -/
def refuted : List (String × Claim) := [
  ("a byte extension for a halfword", claim aboveNine (extended true) [.signed 10#5 16]),
  ("subtraction is not commutative", claim [0x40b50533#32] [0x40a58533#32]),
  ("different immediate constants", claim [0x00351513#32] [0x00251513#32]),
  ("signed and unsigned comparisons differ", claim [0x00b52533#32] [0x00b53533#32]),
  ("arithmetic and logical right shifts differ", claim [0x40b55533#32] [0x00b55533#32]),
  ("left shifts by one and two differ", claim [0x00151513#32] [0x00251513#32]),
  ("another result", claim [0x00150513#32] [0x00250513#32]),
  -- `add a0, a0, a1; add a0, a0, a2` against `add a0, a0, a1` twice
  ("one number added twice and another one not at all", claim [0x00b50533#32, 0x00c50533#32]
    [0x00b50533#32, 0x00b50533#32]),
  -- `li ra, 4`
  ("another return address", claim [0x00400093#32] [] [] [1#5]),
  ("limit includes the boundary", claim [0x06453513#32] [0x00100513#32] [.below 10#5 101#32]),
  ("another result below a limit", claim [0x06352513#32] [0x00100513#32] [.below 10#5 100#32]),
  -- `andi a0, a0, 7` against `li a0, 0`
  ("one more bit than a multiple of four leaves out", claim [0x00757513#32] [0x00000513#32] [.multipleOf 10#5 4]),
  ("another result with two words that are apart", wordsApart (claim [0x00150513#32] [0x00250513#32])),
  -- `slli t0, a0, 13; xor t0, t0, a0; lui t1, 0x12345; xor t0, t0, t1; sltiu a0, t0, 1`
  -- against `li a0, 0`: a single input in four billion shows the difference
  ("a rare input", claim
    [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32, 0x0062c2b3#32, 0x0012b513#32] [0x00000513#32]
    [] [5#5, 6#5]),
  -- `xori a0, a0, 4` in place of `xori a0, a0, 5`
  ("a difference on one of the ways", otherOrder 0x00454513#32),
  ("`blt` against `bgeu`", opposite 0x00b54463#32 0x00b57463#32),
  ("a branch that is not always taken", claim limited [] [.below 10#5 101#32, .eq 11#5 100#32]),
  -- `andi t0, a0, 3; add a1, a1, t0; li a0, 0`
  ("a difference after four rounds", oneByOne [0x00357293#32, 0x005585b3#32, 0x00000513#32]),
  ("a difference only if there are eight rounds", lastRound)]

/-- Code that some input does not get through, on the way that is followed. The reason names such an input. -/
def tooLong : List (String × Claim × List String) := [
  -- `lw a0, 0(a0)` against itself
  ("a load in memory that the claim names", withMemory (claim [0x00052503#32] [0x00052503#32]),
    ["With all registers 0", "the left code gets to instruction 1, 00052503, which loads from the four bytes at " ++
      "a0, and no condition says that this is a multiple of 4"]),
  -- `slli t0, a0, 13; xor t0, t0, a0; lui t1, 0x12345; bne t0, t1, 1f; sw a0, 0(a0); 1:` against itself: only one
  -- input in four billion gets to the store, and the solver has to find it
  ("a store for a rare input", withMemory (claim
      [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32, 0x00629463#32, 0x00a52023#32]
      [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32, 0x00629463#32, 0x00a52023#32]),
    ["a0 = 0x", "the left code gets to instruction 5, 00a52023, which stores to the four bytes at a0"]),
  ("a branch out of the code for one input", claim wayOut [0x00150513#32] [.below 10#5 101#32, .eq 11#5 100#32],
    ["a0 = 0x00000064", "the left code gets to instruction 1, 00b57863, which leads out of the code"]),
  ("a branch out of the code on both sides for one input",
    claim wayOut wayOut [.below 10#5 101#32, .eq 11#5 100#32],
    ["a0 = 0x00000064", "the left code gets to instruction 1, 00b57863, which leads out of the code"]),
  -- `slli t0, a0, 13; xor t0, t0, a0; lui t1, 0x12345; beq t0, t1, .+16` against the first three
  ("a branch out of the code for a rare input", claim [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32]
      [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32, 0x00628863#32],
    ["a0 = 0x", "the right code gets to instruction 4, 00628863, which leads out of the code"]),
  -- `1: addi a0, a0, -1; bnez a0, 1b` against itself
  ("a loop with 2 ^ 32 rounds", claim [0xfff50513#32, 0xfe051ee3#32] [0xfff50513#32, 0xfe051ee3#32],
    ["With all registers 0", "the left code does not return within 4096 steps"]),
  -- `li t0, 5; 1: beq a0, t0, 1b` against itself and against the same without the loop
  ("a loop without an end for one input", claim [0x00500293#32, 0x00550063#32] [0x00500293#32, 0x00550063#32],
    ["a0 = 0x00000005", "the left code does not return within 4096 steps"]),
  ("a loop without an end against no loop", claim [0x00500293#32] [0x00500293#32, 0x00550063#32],
    ["a0 = 0x00000005", "the right code does not return within 4096 steps"]),
  -- `slli t0, a0, 13; xor t0, t0, a0; lui t1, 0x12345; bne t0, t1, 1f; 2: j 2b; 1:` against the first three:
  -- only one input in four billion never gets to the end, and the solver has to find it
  ("a loop without an end for a rare input", claim
      [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32, 0x00629463#32, 0x0000006f#32]
      [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32],
    ["a0 = 0x", "the left code does not return within 4096 steps"]),
  -- `li t0, 0; 1: addi t0, t0, 1; bltu t0, a0, 1b` against itself
  ("a loop with many rounds for most inputs",
    claim [0x00000293#32, 0x00128293#32, 0xfea2eee3#32] [0x00000293#32, 0x00128293#32, 0xfea2eee3#32],
    ["a0 = 0x", "the left code does not return within 4096 steps"])]

/--
A third of `a0` in two ways. Both take the same estimate, and `r` is what it leaves over. They divide `r + more` by
three, as `((r + more) * 11) >> 5` and as `((r + more) * 43) >> 7`. That is the same as long as `r + more` is below 32,
and `r` is at most 15. A SAT solver does not find that limit.
-/
def thirds (more : List RV32.Word) : Claim :=
  let common : List RV32.Word := [
    0x00455713#32, 0x00255793#32, 0x00e787b3#32, 0x0047d713#32, 0x00f70733#32, 0x00875793#32,
    0x00e787b3#32, 0x0107d693#32, 0x00f686b3#32, 0x00169793#32, 0x00d787b3#32, 0x40f50733#32] ++ more ++
    [0x00171793#32, 0x00e787b3#32, 0x00279793#32, 0x40e787b3#32]
  claim (common ++ [0x0057d793#32, 0x00d78533#32])
    (common ++ [0x00279793#32, 0x40e787b3#32, 0x0077d793#32, 0x00d78533#32])
    (mayDiffer := [13#5, 14#5, 15#5])

/-- `addi a4, a4, 16`: what is left over is then at most 31. -/
def below32 : List RV32.Word := [0x01070713#32]

/-- `addi a4, a4, 17`: what is left over is then at most 32. -/
def upTo32 : List RV32.Word := [0x01170713#32]

/-- Claims that hold because what is left over is small. -/
def divisions : List (String × Claim) :=
  [("a third of a number", thirds []), ("a third with at most 31 left over", thirds below32)]

/--
The product of `a0` and `a1` from 32 shifts and sums, against the product of `a1` and `a0`. Both are the same, but that
is far too hard for a SAT solver.
-/
def products : Claim :=
  let code (round : List RV32.Word) : List RV32.Word :=
    0x00000293#32 :: (List.replicate 32 round).flatten ++ [0x00028513#32]
  claim (code [0x0015f313#32, 0x40600333#32, 0x00a37333#32, 0x006282b3#32, 0x00151513#32, 0x0015d593#32])
    (code [0x00157313#32, 0x40600333#32, 0x00b37333#32, 0x006282b3#32, 0x00159593#32, 0x00155513#32])
    (mayDiffer := [5#5, 6#5, 11#5])

/--
Gives up the left side after each number of steps up to 40. The claim holds, but the solver must not say so if
there are inputs for which the code needs more than that.
-/
def everyLimit (label : String) (c : Claim) (needed : Nat) : IO Result := IO.FS.withTempDir fun dir => do
  let w ← Workshop.setUp dir c
  let results ← (List.range 41).mapM fun limit => do
    let settled ← match Sat.problem c [] { steps := [limit, 100] } { steps := [100] } with
      -- not even one way through the code has got to a `ret`
      | none => pure false
      | some p => pure ((← Sat.solve dir (w.programs / "cadical") p 60) matches .contradiction _)
    return check s!"{label}, limit {limit} of {needed}: {settled}" (settled == (needed ≤ limit))
  return .all results

/-- How many clauses the solver gets for a claim. -/
def clauses (c : Claim) : Option Nat :=
  (Sat.problem c [] { steps := [c.left.length] } { steps := [c.right.length] }).map (·.cnf.clauses.size)

def suite : Suite where
  name := "search for equivalence proofs"
  run _ := do
    let search (c : Claim) (seconds := 120) : IO Equivalent.Outcome := IO.FS.withTempDir fun dir => do
      Equivalent.prove (← Workshop.setUp dir c) seconds
    let describe : Equivalent.Outcome → String
      | .proved _ => "proved"
      | .different input => s!"different: {repr input}"
      | .refuted input _ => s!"refuted: {repr input}"
      | .failed reason => s!"failed: {reason}"
    let group (cases : List (String × Claim)) (good : Claim → Equivalent.Outcome → Bool) :
        List (IO Result) :=
      cases.map fun (label, c) => do
        let outcome ← search c
        return check s!"{label}: {describe outcome}" (good c outcome)
    sideBySide <|
      [do
        let some problem := Sat.problem swapped [] { steps := [swapped.left.length] }
            { steps := [swapped.right.length] }
          | return check "solver input has a problem" false
        let cnf := problem.cnf
        let some i := cnf.bits.findIdx? (· < 1024)
          | return check "solver input has an input bit" false
        let unix := problem.input cnf 32 s!"v {i + 1}\n"
        let windows := problem.input cnf 32 s!"v {i + 1}\r\n"
        return check "solver input reads Windows line endings" (unix == windows && unix != problem.input cnf 32 "")] ++
      group (nothingNew ++ proved ++ divisions ++ rangeEnds true ++ constants ++ withBranches ++ withLoops ++ mixed)
        (fun _ outcome => outcome matches .proved _) ++
      group (refuted ++ [("a third with at most 32 left over", thirds upTo32)] ++ rangeEnds false ++ mixedRefuted)
          (fun c outcome => match outcome with
        | .different input => shows c input.state searchStepLimit none
        | _ => false) ++
      -- the input shows no difference, and no input takes more steps, so asking again would not help
      group [("a return address that is not a multiple of four", misaligned)]
        (fun _ outcome => outcome matches .refuted ..) ++
      group [("conditions that nothing meets", claim [] [] [.below 10#5 0#32])]
        (fun _ outcome => outcome matches .failed "No input meets the condition a0 below 0x00000000 (unsigned).") ++
      group ([(8, 128#32), (8, 0xffffff7f#32), (16, 0x8000#32), (16, 0xffff7fff#32)].map fun (bits, value) =>
          (s!"a signed range of {bits} bits and {value.toHex}, outside of it",
            claim [] [] [.signed 10#5 bits, .eq 10#5 value]))
        (fun _ outcome => match outcome with
          | .failed why => why.startsWith "No input meets the conditions a0 from -"
          | _ => false) ++
      -- `sub a0, a0, a1; snez a0, a0` against `li a0, 1`: the same if the two words do not start at one place
      group [("a condition that the solver does not know", claim [0x40b50533#32, 0x00a03533#32] [0x00100513#32]
          [.apart ⟨10#5, 0#32, 4, .read⟩ ⟨11#5, 0#32, 4, .read⟩])] (fun c outcome => match outcome with
        | .refuted input _ => (Different.simplify c input).isNone &&
          c.assume.any fun cond => !decide (cond.Holds input.regs)
        | _ => false) ++
      tooLong.flatMap (fun (label, c, words) => group [(label, c)] fun _ outcome => match outcome with
        | .failed reason => words.all (reason.contains ·)
        | _ => false) ++
      group (sameProducts ++ withProducts) (fun _ outcome => outcome matches .proved _) ++
      -- the solver may name an input without a difference, because it knows little about a product
      group otherProducts (fun _ outcome => outcome matches .different _ | .refuted ..) ++
      otherProducts.map (fun (label, c) => do
        let found := (← Different.find c 10000).input
        return check s!"{label}, with trial runs: {repr found}" (found.any fun input =>
          shows c input.state searchStepLimit none)) ++
      group unclearProducts (fun c outcome => match outcome with
        | .refuted input _ => (Different.simplify c input).isNone
        | _ => false) ++
      -- seven rounds of four steps, and the branch that leaves the loop
      [everyLimit "a loop against a sum" allAtOnce 29] ++
      [do
        let outcome ← search products 3
        return check s!"too hard for the solver: {describe outcome}" (match outcome with
          | .failed reason => reason.startsWith "The SAT solver found no answer in "
          | _ => false)] ++
      -- if one clause is empty, there is nothing left for the solver
      (("three rounds", threeRounds) :: nothingNew).map (fun (label, c) =>
        return check s!"{label}: the solver has something to do" <|
          (Sat.problem c [] { steps := [1000] } { steps := [1000] }).any (·.cnf.clauses.any (·.isEmpty))) ++
      -- the numbers from before there were branches, which must not make other claims harder
      [("swapped", swapped, 437), ("absolute", absolute, 1577), ("larger", larger, 1965)].map
        fun (label, c, most) => do
          let count := clauses c
          return check s!"{label}: {count} clauses and not {most} at most" (count.any (· ≤ most))

end Tests.Equivalent
