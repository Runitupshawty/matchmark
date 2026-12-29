/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Plan
import Tests.Code

/-! Checks which places a proof keeps apart, when a register holds different numbers on the ways to an instruction. -/

set_option autoImplicit false

namespace Tests.Apart

open Matchmark Matchmark.Prove RV32 Code

private def ret : Word := 0x00008067#32
private def blt := branch 4

private def four : Part := ⟨a0, 0, 4, .read⟩
private def scratch : Part := ⟨sp, -4, 4, .scratch⟩

/-- Code in which an address depends on the way to it, and what its plan says -/
private structure Example where
  name : String
  memory : List Part
  assume : List Cond := []
  code : List Word
  /-- the numbers in the bytes from `a0` on, for each run -/
  bytes : List (List (BitVec 8))
  steps : List Nat
  apart : List Sat.Apart
  /-- the instructions at which one place becomes two -/
  split : List Nat := []

/--
Each round goes on in one of two lists, and there are `size` rounds. The index in the first list is on the stack.
`sw zero, -4(sp); li a5, 0; 1: lw a4, -4(sp); add t0, a0, a4; lbu a2, 0(t0); add t1, a1, a5; lbu a3, 0(t1);`
`beqz a2, 2f; addi a4, a4, 1; sw a4, -4(sp); j 3f; 2: addi a5, a5, 1; 3: add t0, a4, a5; li t1, size;`
`blt t0, t1, 1b; mv a0, a4; ret`
-/
private def twoLists (size : Nat) : Example where
  name := s!"two lists of {size}"
  memory := [⟨a0, 0, size, .read⟩, ⟨a1, 0, size, .read⟩, scratch]
  assume := [.apart ⟨a0, 0, size, .read⟩ scratch, .apart ⟨a1, 0, size, .read⟩ scratch]
  code := [sw zero (-4) sp, addi a5 zero 0, lw a4 (-4) sp, add t0 a0 a4, lbu a2 0 t0, add t1 a1 a5, lbu a3 0 t1,
    beq a2 zero 16, addi a4 a4 1, sw a4 (-4) sp, jump 8, addi a5 a5 1, add t0 a4 a5, addi t1 zero size,
    blt t0 t1 (-48), addi a0 a4 0, ret]
  bytes := [.replicate size 0, .replicate size 1, 1 :: .replicate (size - 1) 0]
  -- the loop up to the end of the `if` for each two numbers with a smaller sum, the rest of it if the sum is not 0
  steps := [2 + (size * (size + 1) / 2) * 10 + ((size + 1) * (size + 2) / 2 - 1) * 3 + 2]
  apart := [{ first := 2, last := 14, reg := 32 }, { first := 2, last := 14, reg := 15 }]

private def examples : List Example := [
  /-
  A sum over four bytes that leaves out the byte behind an odd one.
  `li a1, 0; 1: add a4, a0, a1; lbu a2, 0(a4); addi a1, a1, 1; andi t0, a2, 1; beqz t0, 2f; addi a1, a1, 1;`
  `2: add a3, a3, a2; li t1, 4; blt a1, t1, 1b; mv a0, a3; ret`
  -/
  { name := "an index that goes up by one or two"
    memory := [four]
    code := [addi a1 zero 0, add a4 a0 a1, lbu a2 0 a4, addi a1 a1 1, andi t0 a2 1, beq t0 zero 8, addi a1 a1 1,
      add a3 a3 a2, addi t1 zero 4, blt a1 t1 (-32), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    -- the loop up to `beqz` and the instruction behind that for each index from 0 to 3, the rest of it for 1 to 5
    steps := [1 + 4 * 6 + 5 * 3 + 2]
    apart := [{ first := 1, last := 9, reg := 11 }] },
  /-
  The same from the last byte to the first one.
  `li a1, 4; 1: add a4, a0, a1; lbu a2, -1(a4); addi a1, a1, -1; andi t0, a2, 1; beqz t0, 2f; addi a1, a1, -1;`
  `2: add a3, a3, a2; bgtz a1, 1b; mv a0, a3; ret`
  -/
  { name := "an index that goes down by one or two"
    memory := [four]
    code := [addi a1 zero 4, add a4 a0 a1, lbu a2 (-1) a4, addi a1 a1 (-1), andi t0 a2 1, beq t0 zero 8,
      addi a1 a1 (-1), add a3 a3 a2, blt zero a1 (-28), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    steps := [1 + 4 * 6 + 5 * 2 + 2]
    apart := [{ first := 1, last := 8, reg := 11, down := true }] },
  /-
  The first one with the index on the stack. The code uses another cell before that one, which comes first in the plan.
  `lbu a3, 0(a0); sw zero, -4(sp); 1: lw a1, -4(sp); add a4, a0, a1; lbu a2, 0(a4); addi a1, a1, 1; sw a1, -4(sp);`
  `andi t0, a2, 1; beqz t0, 2f; lw a1, -4(sp); addi a1, a1, 1; sw a1, -4(sp); 2: add a3, a3, a2; lw a1, -4(sp);`
  `li t1, 4; blt a1, t1, 1b; mv a0, a3; ret`
  -/
  { name := "an index in memory"
    memory := [four, scratch]
    assume := [.apart four scratch]
    code := [lbu a3 0 a0, sw zero (-4) sp, lw a1 (-4) sp, add a4 a0 a1, lbu a2 0 a4, addi a1 a1 1, sw a1 (-4) sp,
      andi t0 a2 1, beq t0 zero 16, lw a1 (-4) sp, addi a1 a1 1, sw a1 (-4) sp, add a3 a3 a2, lw a1 (-4) sp,
      addi t1 zero 4, blt a1 t1 (-52), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    steps := [2 + 4 * 10 + 5 * 4 + 2]
    apart := [{ first := 2, last := 15, reg := 32 }] },
  twoLists 3,
  /-
  Three bytes from the last to the first one, of which the odd ones go to the end of a buffer.
  `li a4, 3; li a5, 3; 1: add t0, a0, a4; lbu a2, -1(t0); addi a4, a4, -1; andi t1, a2, 1; beqz t1, 2f;`
  `addi a5, a5, -1; add t1, a1, a5; sb a2, 0(t1); 2: bnez a4, 1b; mv a0, a5; ret`
  -/
  { name := "an index that goes down or stays the same"
    memory := [⟨a0, 0, 3, .read⟩, ⟨a1, 0, 3, .write⟩]
    assume := [.apart ⟨a0, 0, 3, .read⟩ ⟨a1, 0, 3, .write⟩]
    code := [addi a4 zero 3, addi a5 zero 3, add t0 a0 a4, lbu a2 (-1) t0, addi a4 a4 (-1), andi t1 a2 1,
      beq t1 zero 16, addi a5 a5 (-1), add t1 a1 a5, sb a2 0 t1, bne a4 zero (-32), addi a0 a5 0, ret]
    bytes := [[0, 0, 0], [1, 1, 1]]
    -- the loop up to its last instruction for 1 + 2 + 3 pairs of numbers, and that one for 2 + 3 + 4 pairs
    steps := [2 + 8 * 6 + 9 + 2]
    apart := [{ first := 2, last := 10, reg := 15, down := true },
      { first := 2, last := 10, reg := 14, down := true }] },
  /-
  The sum of the first example over two bytes, calculated twice.
  `li a5, 2; 1: li a1, 0; 2: add a4, a0, a1; lbu a2, 0(a4); addi a1, a1, 1; andi t0, a2, 1; beqz t0, 3f;`
  `addi a1, a1, 1; 3: add a3, a3, a2; li t1, 2; blt a1, t1, 2b; addi a5, a5, -1; bnez a5, 1b; mv a0, a3; ret`
  -/
  { name := "a loop in a loop"
    memory := [four]
    code := [addi a5 zero 2, addi a1 zero 0, add a4 a0 a1, lbu a2 0 a4, addi a1 a1 1, andi t0 a2 1, beq t0 zero 8,
      addi a1 a1 1, add a3 a3 a2, addi t1 zero 2, blt a1 t1 (-32), addi a5 a5 (-1), bne a5 zero (-44),
      addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    steps := [1 + 2 * (1 + 2 * 6 + 3 * 3 + 2) + 2]
    -- the start of the inner loop has its turn after the rest of it
    apart := [{ first := 1, last := 9, reg := 11 }] },
  /-
  A sum that takes each byte twice, and leaves out the byte behind an odd one.
  `li a1, 0; 1: addi a1, a1, 2; li a5, 2; 2: add a4, a0, a1; lbu a2, -2(a4); add a3, a3, a2; addi a5, a5, -1;`
  `bnez a5, 2b; andi t0, a2, 1; bnez t0, 3f; addi a1, a1, -1; 3: li t1, 3; blt a1, t1, 1b; mv a0, a3; ret`
  -/
  { name := "an index that changes behind an inner loop"
    memory := [four]
    code := [addi a1 zero 0, addi a1 a1 2, addi a5 zero 2, add a4 a0 a1, lbu a2 (-2) a4, add a3 a3 a2,
      addi a5 a5 (-1), bne a5 zero (-16), andi t0 a2 1, bne t0 zero 8, addi a1 a1 (-1), addi t1 zero 3,
      blt a1 t1 (-44), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    -- for each index from 0 to 2 a round with its end on both ways, and the first instruction for 2 a second time
    steps := [1 + 3 * (2 + 2 * 5 + 3 + 2 * 2) + 1 + 2]
    apart := [{ first := 1, last := 12, reg := 11 }] },
  /-
  Two rounds, and only the load in each of them needs the number.
  `li a5, 2; 1: mv a4, a0; beqz a2, 2f; mv a4, a1; 2: lw a2, 0(a4); addi a5, a5, -1; bnez a5, 1b; mv a0, a2; ret`
  -/
  { name := "one of two parts of memory in each round"
    memory := [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩]
    code := [addi a5 zero 2, addi a4 a0 0, beq a2 zero 8, addi a4 a1 0, lw a2 0 a4, addi a5 a5 (-1),
      bne a5 zero (-20), addi a0 a2 0, ret]
    bytes := [[]]
    steps := [1 + 2 * (3 + 2 + 2) + 2]
    -- the start of the loop has its turn after the rest of it, and the load the third one
    apart := [{ first := 3, last := 3, reg := 14 }] },
  /-
  Two lists from the end to the start: behind a zero in the first one, the second one goes on.
  `li a5, 3; 1: lbu a2, 2(a0); addi a0, a0, -1; addi a1, a1, -1; addi a5, a5, -1; bnez a2, 2f; mv a0, a1;`
  `2: bnez a5, 1b; mv a0, a2; ret`
  -/
  { name := "a pointer that changes to another list"
    memory := [⟨a0, 0, 3, .read⟩, ⟨a1, 0, 3, .read⟩]
    code := [addi a5 zero 3, lbu a2 2 a0, addi a0 a0 (-1), addi a1 a1 (-1), addi a5 a5 (-1), bne a2 zero 8,
      addi a0 a1 0, bne a5 zero (-24), addi a0 a2 0, ret]
    bytes := [[1, 1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 1]]
    -- one place in the first round up to the end of the `if`, and from there on one for each list
    steps := [1 + 6 + 2 + 2 * (2 * 7) + 2]
    -- from the end of the loop to its start, which has its turn after the rest of it
    apart := [{ first := 6, last := 7, reg := 10, down := true }] },
  /-
  `beqz a2, 1f; mv a0, a1; 1: lw a3, 0(a0); lw a4, 4(a0); add a0, a3, a4; ret`
  -/
  { name := "one of two parts of memory"
    memory := [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩]
    code := [beq a2 zero 8, addi a0 a1 0, lw a3 0 a0, lw a4 4 a0, add a0 a3 a4, ret]
    bytes := [[]]
    steps := [2 + 2 * 2 + 2]
    apart := [{ first := 2, last := 3, reg := 10 }] },
  /-
  Once the numbers in one of the two registers stay apart, so do those in the other one.
  `li a3, 0; beqz a2, 1f; mv a0, a1; li a3, 4; 1: add a0, a0, a3; lw a0, 0(a0); ret`
  -/
  { name := "an address from two registers"
    memory := [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩]
    code := [addi a3 zero 0, beq a2 zero 12, addi a0 a1 0, addi a3 zero 4, add a0 a0 a3, lw a0 0 a0, ret]
    bytes := [[]]
    steps := [4 + 2 * 2 + 1]
    apart := [{ first := 4, last := 5, reg := 13 }] },
  /-
  The numbers differ from the first meeting on, and not only from that behind the copies.
  `beqz a2, 1f; mv a0, a1; 1: beqz a3, 2f; mv a5, a0; j 3f; 2: mv a5, a0; 3: lw a0, 0(a5); ret`
  -/
  { name := "an address that is copied on two ways"
    memory := [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩]
    code := [beq a2 zero 8, addi a0 a1 0, beq a3 zero 12, addi a5 a0 0, jump 8, addi a5 a0 0, lw a0 0 a5, ret]
    bytes := [[]]
    steps := [2 + 2 * 5 + 1]
    apart := [{ first := 2, last := 6, reg := 10 }] },
  /-
  The copy in `a5` is overwritten before the address is used.
  `mv a5, a0; beqz a2, 1f; mv a0, a1; mv a5, a1; 1: li a5, 0; lw a0, 0(a0); ret`
  -/
  { name := "a copy that nobody needs"
    memory := [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩]
    code := [addi a5 a0 0, beq a2 zero 12, addi a0 a1 0, addi a5 a1 0, addi a5 zero 0, lw a0 0 a0, ret]
    bytes := [[]]
    steps := [4 + 2 * 2 + 1]
    apart := [{ first := 4, last := 5, reg := 10 }] },
  /-
  Only the load behind the loop needs the number, and the rounds of the loop stay apart as well.
  `lbu a2, 0(a0); li a1, 0; 1: andi t0, a2, 1; srli a2, a2, 1; beqz t0, 2f; addi a1, a1, 1; 2: addi a1, a1, 1;`
  `li t1, 3; blt a1, t1, 1b; add a4, a0, a1; lbu a0, -1(a4); ret`
  -/
  { name := "a number from a loop"
    memory := [four]
    code := [lbu a2 0 a0, addi a1 zero 0, andi t0 a2 1, srli a2 a2 1, beq t0 zero 8, addi a1 a1 1, addi a1 a1 1,
      addi t1 zero 3, blt a1 t1 (-24), add a4 a0 a1, lbu a0 (-1) a4, ret]
    bytes := [[0, 0, 0, 0], [255, 255, 255, 255]]
    -- for 1 and 2 the end of the round before that comes first
    steps := [2 + 5 + 2 * 8 + 5 + 4 + 1]
    apart := [{ first := 2, last := 10, reg := 11 }] },
  /-
  The rounds go back to the start from two places, and that is where the addresses meet.
  `mv a4, a0; li a5, 2; 1: lbu a2, 0(a4); addi a5, a5, -1; beqz a5, 2f; mv a4, a0; bnez a2, 1b; mv a4, a1; j 1b;`
  `2: mv a0, a2; ret`
  -/
  { name := "two ways back to the start of a loop"
    memory := [four, ⟨a1, 0, 4, .read⟩]
    code := [addi a4 a0 0, addi a5 zero 2, lbu a2 0 a4, addi a5 a5 (-1), beq a5 zero 20, addi a4 a0 0,
      bne a2 zero (-16), addi a4 a1 0, jump (-24), addi a0 a2 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    steps := [2 + 7 + 2 * 3 + 2]
    apart := [{ first := 8, last := 8, reg := 14 }] },
  /-
  The end of a text in which an odd byte has another one behind it. For a while `a1` holds the byte, and not the index.
  `li a1, 0; 1: add a4, a0, a1; mv a5, a1; lbu a1, 0(a4); andi t0, a1, 1; mv a2, a1; addi a1, a5, 1; beqz t0, 2f;`
  `addi a1, a5, 2; 2: bnez a2, 1b; mv a0, a1; ret`
  -/
  { name := "the end of a text"
    memory := [four]
    code := [addi a1 zero 0, add a4 a0 a1, addi a5 a1 0, lbu a1 0 a4, andi t0 a1 1, addi a2 a1 0, addi a1 a5 1,
      beq t0 zero 8, addi a1 a5 2, bne a2 zero (-32), addi a0 a1 0, ret]
    bytes := [[0, 0, 0, 0], [2, 1, 0, 0]]
    -- the claim has no byte with the index 4, and no run gets to the start of the loop with 4 or 5
    steps := [1 + 6 + 3 * 9 + 3, 1, 2]
    apart := [{ first := 1, last := 9, reg := 11 }] },
  /-
  The same register holds one of two addresses, then one of them, and then again one of two.
  `mv a4, a0; beqz a2, 1f; mv a4, a1; 1: lbu a3, 0(a4); mv a4, a0; beqz a3, 2f; mv a4, a1; 2: addi a5, a3, 1;`
  `lbu a0, 0(a4); ret`
  -/
  { name := "two parts of the code"
    memory := [four, ⟨a1, 0, 4, .read⟩]
    code := [addi a4 a0 0, beq a2 zero 8, addi a4 a1 0, lbu a3 0 a4, addi a4 a0 0, beq a3 zero 8, addi a4 a1 0,
      addi a5 a3 1, lbu a0 0 a4, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    steps := [3 + 2 + 3 + 2 * 2 + 1]
    apart := [{ first := 7, last := 8, reg := 14 }, { first := 3, last := 3, reg := 14 }] },
  /-
  The first byte of a word is also used alone, and one of the two uses is behind the address that needs a number.
  `lbu a4, 0(a0); mv a5, a0; beqz a4, 1f; mv a5, a1; 1: lw a5, 4(a5); lw a0, 0(a0); add a0, a0, a5; ret`
  -/
  { name := "a byte and its word"
    memory := [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩]
    code := [lbu a4 0 a0, addi a5 a0 0, beq a4 zero 8, addi a5 a1 0, lw a5 4 a5, lw a0 0 a0, add a0 a0 a5, ret]
    bytes := [[0], [1]]
    steps := [4 + 2 + 3]
    apart := [{ first := 4, last := 4, reg := 15 }] },
  /-
  Looks for a byte, and loads the one behind it.
  `li a2, 0; 1: add a3, a0, a2; lbu a4, 0(a3); beq a4, a1, 2f; addi a2, a2, 1; li t0, 3; bne a2, t0, 1b;`
  `2: add a3, a0, a2; lbu a0, 1(a3); ret`
  -/
  { name := "an address behind a loop"
    memory := [⟨a0, 0, 5, .read⟩]
    code := [addi a2 zero 0, add a3 a0 a2, lbu a4 0 a3, beq a4 a1 16, addi a2 a2 1, addi t0 zero 3,
      bne a2 t0 (-20), add a3 a0 a2, lbu a0 1 a3, ret]
    bytes := [[0, 0, 0, 0, 0], [1, 1, 1, 1, 1]]
    steps := [1 + 3 * 6 + 4 * 2 + 1]
    apart := [{ first := 7, last := 8, reg := 12 }] },
  /-
  One of two words, and a bit that no address needs. `slt a2, a1, a2; sltiu a1, a1, 5; slli a1, a1, 2; add a0, a0, a1;`
  `lw a0, 0(a0); ret`
  -/
  { name := "a table of two words"
    memory := [⟨a0, 0, 8, .read⟩]
    code := [slt a2 a1 a2, sltiu a1 a1 5, slli a1 a1 2, add a0 a0 a1, lw a0 0 a0, ret]
    bytes := [[]]
    steps := [2 + 2 * 3 + 1]
    apart := [{ first := 2, last := 4, reg := 11 }]
    split := [1] },
  /-
  The first or the second byte. `srli a1, a1, 31; add a2, a0, a1; li a1, 0; lbu a0, 0(a2); ret`
  -/
  { name := "a bit that is lost before the load"
    memory := [⟨a0, 0, 2, .read⟩]
    code := [srli a1 a1 31, add a2 a0 a1, addi a1 zero 0, lbu a0 0 a2, ret]
    bytes := [[]]
    steps := [1 + 2 * 3 + 1]
    apart := [{ first := 1, last := 3, reg := 11 }]
    split := [0] },
  /-
  The number is copied before it is used. `sltiu a1, a1, 5; slli a1, a1, 1; mv a3, a1; add a0, a0, a3; lbu a0, 0(a0);`
  `ret`
  -/
  { name := "a copy of a number made from a bit"
    memory := [⟨a0, 0, 4, .read⟩]
    code := [sltiu a1 a1 5, slli a1 a1 1, addi a3 a1 0, add a0 a0 a3, lbu a0 0 a0, ret]
    bytes := [[]]
    steps := [1 + 2 * 4 + 1]
    apart := [{ first := 1, last := 4, reg := 11 }]
    split := [0] },
  /-
  One of three bytes. `slt a3, a1, a2; sltu a1, a1, a2; add a1, a1, a3; add a0, a0, a1; lbu a0, 0(a0); ret`
  -/
  { name := "a sum of two bits"
    memory := [⟨a0, 0, 3, .read⟩]
    code := [slt a3 a1 a2, sltu a1 a1 a2, add a1 a1 a3, add a0 a0 a1, lbu a0 0 a0, ret]
    bytes := [[]]
    steps := [1 + 2 * (1 + 2 * 3) + 1]
    apart := [{ first := 1, last := 4, reg := 13 }, { first := 2, last := 4, reg := 11 }]
    split := [0, 1] },
  /-
  A sum over four bytes that leaves out the byte behind an odd one, without a branch for that.
  `li a1, 0; 1: add a4, a0, a1; lbu a2, 0(a4); andi t0, a2, 1; addi a1, a1, 1; add a1, a1, t0; add a3, a3, a2;`
  `li t1, 4; blt a1, t1, 1b; mv a0, a3; ret`
  -/
  { name := "an index that goes up by one and a bit"
    memory := [four]
    code := [addi a1 zero 0, add a4 a0 a1, lbu a2 0 a4, andi t0 a2 1, addi a1 a1 1, add a1 a1 t0, add a3 a3 a2,
      addi t1 zero 4, blt a1 t1 (-28), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    steps := [1 + 4 * (3 + 2 * 2) + 5 * 3 + 2]
    apart := [{ first := 1, last := 8, reg := 11 }, { first := 3, last := 4, reg := 5 }]
    split := [3] },
  /-
  The same with two bytes less behind a small one. The register of the bit is used twice, and only the comparison has
  a result that is 0 or 1.
  `li a1, 0; 1: add a4, a0, a1; lbu a2, 0(a4); andi t0, a2, 7; sltiu t0, t0, 3; addi t0, t0, 1; add a1, a1, t0;`
  `add a3, a3, a2; li t1, 4; blt a1, t1, 1b; mv a0, a3; ret`
  -/
  { name := "a bit that changes in its register"
    memory := [four]
    code := [addi a1 zero 0, add a4 a0 a1, lbu a2 0 a4, andi t0 a2 7, sltiu t0 t0 3, addi t0 t0 1, add a1 a1 t0,
      add a3 a3 a2, addi t1 zero 4, blt a1 t1 (-32), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [255, 255, 255, 255]]
    steps := [1 + 4 * (4 + 2 * 2) + 5 * 3 + 2]
    apart := [{ first := 1, last := 9, reg := 11 }, { first := 4, last := 5, reg := 5 }]
    split := [4] },
  /-
  The next round adds the bit.
  `li a1, 0; li t0, 0; 1: li t1, 3; add a1, a1, t0; add a4, a0, a1; lbu a2, 0(a4); addi a1, a1, 1; andi t0, a2, 1;`
  `add a3, a3, a2; blt a1, t1, 1b; mv a0, a3; ret`
  -/
  { name := "a bit for the next round"
    memory := [four]
    code := [addi a1 zero 0, addi t0 zero 0, addi t1 zero 3, add a1 a1 t0, add a4 a0 a1, lbu a2 0 a4, addi a1 a1 1,
      andi t0 a2 1, add a3 a3 a2, blt a1 t1 (-28), addi a0 a3 0, ret]
    bytes := [[0, 0, 0, 0], [1, 1, 1, 1]]
    -- the last two instructions of the loop for four numbers with each bit, and for 3 and the bit 0 a second time
    steps := [2 + 5 * 6 + (4 * 2 + 1) * 2 + 2]
    apart := [{ first := 2, last := 9, reg := 5 }, { first := 2, last := 9, reg := 11 }]
    split := [7] }]

private def claim (memory : List Part) (assume : List Cond) (left right : List Word) : Claim :=
  inMemory memory left right [a0, a1, a2, a3, a4, a5, t0, t1] ([fourAt a0, fourAt a1, fourAt sp] ++ assume)

/-- A run for each of these lists, which are the bytes from `a0` on -/
private def runs (bytes : List (List (BitVec 8))) : List Input :=
  bytes.map fun bytes =>
    { registers := [(a0, 4096), (a1, 8192), (sp, 12288)],
      bytes := bytes.zipIdx.map fun (byte, index) => (.ofNat 32 (4096 + index), byte) }

/-- The plans, if no byte of the memory is in two cells -/
private def plans (c : Claim) (bytes : List (List (BitVec 8))) : Except String Sat.Plans := do
  let plans ← Sat.plans c (runs bytes)
  let twice := plans.cells.any fun one => plans.cells.any fun other =>
    one != other && one.reg == other.reg && (other.offset - one.offset).toNat < one.size
  if twice then .error s!"cells that share a byte: {repr plans.cells}" else .ok plans

/-- The plan is this one, on whichever side the code is. -/
private def planned (e : Example) : Result :=
  let claim := claim e.memory e.assume
  let both := (plans (claim e.code e.code) e.bytes).map fun plans => (plans.left, plans.right)
  let left := (plans (claim e.code []) e.bytes).map (·.left)
  let right := (plans (claim [] e.code) e.bytes).map (·.right)
  let turns := (Sat.allTurns (claim e.code []).left).1
  let plan : Sat.Plan := { steps := e.steps, turns, apart := e.apart, split := e.split }
  let wrong (side : String) (found : Except String Sat.Plan) : Result :=
    match found with
    | .ok found => check s!"{e.name}, {side}: {repr found}" (found == plan)
    | .error why => check s!"{e.name}, {side}: {why}" false
  .all [wrong "left" left, wrong "right" right, wrong "left of the same code" (both.map (·.1)),
    wrong "right of the same code" (both.map (·.2))]

/-- The left side gets to the same number as the right one, which takes it for an address. -/
private def otherSide : Result :=
  let same := [beq a2 zero 8, addi a0 a1 0, addi a3 a0 4]
  let c := claim [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩] [] (same ++ [ret]) (same ++ [lw a4 0 a3, ret])
  match plans c [[]] with
  | .ok { right, .. } => check s!"an address that the other side has as a number: {repr right}" <|
    right.apart == [{ first := 2, last := 3, reg := 10 }] && right.steps == [2 + 2 * 2 + 1]
  | .error why => check s!"an address that the other side has as a number: {why}" false

/--
With too many addresses of this kind or too many places there is no plan, and the reason names the first address. If
the address depends on a number that is not 0 or 1, nothing stays apart, but the load has a table.
-/
private def noPlan : Result :=
  let one := [addi a4 a0 0, beq a2 zero 8, addi a4 a1 0, lw a3 0 a4]
  let addresses := claim [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩] [] ((List.replicate 17 one).flatten ++ [ret]) []
  let twoOrNone := claim [⟨a0, 0, 4, .read⟩] [] [andi a1 a1 2, add a0 a0 a1, lbu a0 0 a0, ret] []
  let lists := twoLists 60
  let places := claim lists.memory lists.assume lists.code []
  let none (name : String) (found : Except String Sat.Plans) (reason : String) : Result :=
    match found with
    | .ok _ => check name false
    | .error why => check s!"{name}: {why}" (why.contains reason)
  .all [none "17 addresses" (plans addresses [[]]) "the left code gets to instruction 4,",
    match plans twoOrNone [[]] with
    | .ok { left, .. } => check s!"a number that is 0 or 2: {repr left}" <|
      left.apart == [] && left.split == [] && left.tables == [{ index := 2, reg := a0, first := 0, count := 4 }]
    | .error why => check s!"a number that is 0 or 2: {why}" false,
    none lists.name (plans places lists.bytes) "the left code gets to instruction 5,"]

/-- Sums for the order of the places: row `48 + n` holds the number `n`. -/
private def sums : Sat.Index Sat.Summed :=
  (List.range 16).foldl (fun sums i => Sat.Total.learn sums (40 + i) (BitVec.ofInt 32 (i - 8)).toNat) .empty

/-- When a place has its turn if `a0` and `a1` have these rows. Its instruction has the turn `turn`. -/
private def turnOf (apart : List Sat.Apart) (turn first second : Nat) : Nat :=
  Sat.turn (some { turns := .empty, apart, split := [] }) sums turn (.of (((List.range 32).set 10 first).set 11 second))

/--
Places in the order in which they go on, each with the turn of its instruction and the numbers in `a0` and `a1`. From
turn 1 to turn 8 they stay apart by `a0`, and from turn 3 to turn 5 also by `a1`.
-/
private def inTurn : List (Nat × Int × Int) := [(0, 7, 7), (1, -1, 7), (2, -1, 7), (3, -1, -2), (5, -1, -2),
  (4, -1, 0), (6, -1, -7), (8, -1, -7), (1, 0, 0), (3, 0, -7), (8, 0, 7), (1, 7, -7), (9, -7, -7), (10, -7, -7)]

private def order : Result := .all <| [false, true].flatMap fun down =>
  let apart : List Sat.Apart := [{ first := 1, last := 8, reg := 10, down }, { first := 3, last := 5, reg := 11, down }]
  let row (n : Int) : Nat := (48 + if down then -n else n).toNat
  let turns := inTurn.map fun (turn, first, second) => turnOf apart turn (row first) (row second)
  let same (name : String) (turn : Nat) (one other : Nat × Nat) (expected : Bool) : Result :=
    check s!"{name}{if down then ", downwards" else ""}"
      ((turnOf apart turn one.1 one.2 == turnOf apart turn other.1 other.2) == expected)
  [check s!"the turns {turns}{if down then " downwards" else ""}" (turns.Pairwise (· < ·)),
    same "another number that does not count" 2 (48, 48) (48, 49) true,
    same "other numbers behind the loop" 9 (48, 48) (49, 49) true,
    -- `a0` and `a1` themselves, and rows of which nothing is known
    same "two first values" 2 (10, 11) (11, 11) false, same "a first value and zero" 2 (10, 11) (48, 11) false,
    same "two unknown numbers" 2 (90, 11) (91, 11) true, same "an unknown number and zero" 2 (90, 11) (48, 11) false]

/-- Turns, and what they become so that they have all of each loop, or are all inside of it -/
private def whole : Result :=
  let loops : List Sat.Loop := [⟨2, 9⟩, ⟨4, 6⟩, ⟨11, 12⟩]
  let ranges : List (Sat.Loop × Sat.Loop) := [(⟨0, 1⟩, ⟨0, 1⟩), (⟨5, 5⟩, ⟨5, 5⟩), (⟨4, 6⟩, ⟨4, 6⟩), (⟨3, 5⟩, ⟨3, 6⟩),
    (⟨5, 7⟩, ⟨4, 7⟩), (⟨0, 5⟩, ⟨0, 9⟩), (⟨9, 10⟩, ⟨2, 10⟩), (⟨6, 11⟩, ⟨2, 12⟩), (⟨1, 12⟩, ⟨1, 12⟩),
    (⟨13, 14⟩, ⟨13, 14⟩)]
  .all <| [loops, loops.reverse].flatMap fun loops => ranges.map fun (turns, expected) =>
    let found := Sat.wholeLoops loops turns
    check s!"{repr turns} becomes {repr found}" (found == expected)

def suite : Suite where
  name := "what stays apart"
  run _ := return .all (examples.map planned ++ [otherSide, noPlan, order, whole])

end Tests.Apart
