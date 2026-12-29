/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Code

/-!
Checks the search for a difference in code that uses memory: which inputs it finds, the fast runs that it is made
of, and what the command line and a certificate say about such an input.
-/

namespace Tests.MemoryDifferent

open Lean (Json)
open Matchmark Matchmark.Prove RV32 Samples Code

/-- Counts the words from `a0` up to the first zero, but at most so many. -/
private def untilZero (most : Int) : List Word :=
  [addi a5 a0 (4 * most), addi a4 zero 0, lw a3 0 a0, beq a3 zero 16, addi a4 a4 1, addi a0 a0 4, bne a0 a5 (-16)]

/-- The same for bytes. -/
private def untilZeroByte (most : Int) : List Word :=
  [addi a5 a0 most, addi a4 zero 0, lbu a3 0 a0, beq a3 zero 16, addi a4 a4 1, addi a0 a0 1, bne a0 a5 (-16)]

/-- The largest of eight words from `a0` on, as signed numbers, and of the number that `a1` holds after `first` -/
private def largest (first : Word) : List Word :=
  [first, addi a5 a0 32, lw a2 0 a0, bge a1 a2 8, addi a1 a2 0, addi a0 a0 4, bne a0 a5 (-16)]

/-- Adds up `a1` words from `a0` on, but leaves out so many of them at the end. -/
private def sumWithout (last : Int) : List Word :=
  [addi a2 zero 0, addi a1 a1 (-last), bge zero a1 24, lw a3 0 a0, add a2 a2 a3, addi a0 a0 4, addi a1 a1 (-1),
    bne a1 zero (-16)]

/-- Loads 3200 words from `a0` on, one after the other, sixteen in each round. -/
private def manyLoads : List Word :=
  [lui a5 0x3000, addi a5 a5 0x200, add a5 a5 a0] ++ (List.range 16).map (fun (k : Nat) => lw a3 (4 * k) a0) ++
    [addi a0 a0 64, bne a0 a5 (-68)]

private def readBoth : List Word := [lw a2 0 a1, lw a3 4 a1, sw a2 0 a0, sw a3 4 a0]
private def inTurn : List Word := [lw a2 0 a1, sw a2 0 a0, lw a3 4 a1, sw a3 4 a0]

private def wordAt (reg : Reg) : Part := ⟨reg, 0, 4, .write⟩

/-- An input with these rows of bytes -/
private def made (registers : List (Reg × Word)) (rows : List (Word × String)) : Input :=
  { registers
    bytes := rows.flatMap fun (first, row) =>
      ((Certificate.rowBytes row).toOption.getD []).mapIdx fun i byte => (first + .ofNat 32 i, byte) }

/--
Claims with a difference, the registers and the bytes of memory that are not zero in the input that the search comes
up with, and what is not the same at the end
-/
private def different :
    List (String × Claim × List (Reg × Word) × List (Word × String) × List (String × String × String)) := [
  ("ten words without the last one", tenWords
    [addi a5 a0 36, addi a4 zero 0, lw a3 0 a0, addi a0 a0 4, add a4 a4 a3, bne a0 a5 (-12), addi a0 a4 0],
    [(a0, 0x1000)], [(0x1024, "01 00 00 00")], [("a0", "0x00000001", "0x00000000")]),
  ("another number is stored", inMemory (pair .write) [sw a1 0 a0] [sw a2 0 a0],
    [(a0, 0x1000), (a2, 1)], [], [("memory at 0x00001000", "00", "01")]),
  ("two stores in the other order", inMemory [wordAt a0, wordAt a1] [sw a2 0 a0, sw a3 0 a1] [sw a3 0 a1, sw a2 0 a0]
    [] [fourAt a0, fourAt a1],
    [(a0, 0x1000), (a1, 0x1000), (a2, 1)], [], [("memory at 0x00001000", "00", "01")]),
  ("a copy that is only right if the parts are apart", inMemory [⟨a0, 0, 8, .write⟩, ⟨a1, 0, 8, .read⟩] readBoth inTurn
    [a2, a3] [fourAt a0, fourAt a1],
    [(a0, 0x1004), (a1, 0x1000)], [(0x1004, "01 00 00 00")], [("memory at 0x00001008", "01", "00")]),
  ("a byte with its sign", inMemory (pair .read) [lb a1 1 a0] [lbu a1 1 a0],
    [(a0, 0x1000)], [(0x1001, "80")], [("a1", "0xffffff80", "0x00000080")]),
  ("a halfword with its sign", inMemory (pair .read) [lh a1 2 a0] [lhu a1 2 a0],
    [(a0, 0x1000)], [(0x1002, "00 80")], [("a1", "0xffff8000", "0x00008000")]),
  ("a byte in place of a halfword", inMemory (pair .write) [sh a1 2 a0] [sb a1 2 a0],
    [(a0, 0x1000)], [(0x1002, "00 01")], [("memory at 0x00001003", "00", "01")]),
  ("a number that memory has to hold", inMemory (pair .read)
    [lui a2 0x12345000, addi a2 a2 0x678, lw a1 4 a0, bne a1 a2 8, addi a3 zero 1]
    [lui a2 0x12345000, addi a2 a2 0x678, lw a1 4 a0],
    [(a0, 0x1000)], [(0x1004, "78 56 34 12")], [("a3", "0x00000001", "0x00000000")]),
  ("a number from a condition", inMemory (pair .read) [lw a2 0 a0, bne a2 a1 8, addi a3 zero 1] [lw a2 0 a0] []
    [fourAt a0, .eq a1 5],
    [(a0, 0x1000), (a1, 5)], [(0x1000, "05 00 00 00")], [("a3", "0x00000001", "0x00000000")]),
  ("an index with a limit", inMemory [⟨a0, 0, 16, .read⟩] [slli a2 a1 2, add a2 a2 a0, lw a3 0 a2]
    [slli a2 a1 2, add a2 a2 a0, lw a3 0 a0] [] [fourAt a0, .below a1 4],
    [(a0, 0x1000), (a1, 1)], [(0x1000, "01 00 00 00")], [("a3", "0x00000000", "0x00000001")]),
  ("an index that is a multiple", inMemory [⟨a0, 0, 16, .read⟩] [add a2 a1 a0, lw a3 0 a2] [add a2 a1 a0, lw a3 0 a0] []
    [fourAt a0, .below a1 16, .multipleOf a1 8],
    [(a0, 0x1000), (a1, 8)], [(0x1000, "01 00 00 00")], [("a3", "0x00000000", "0x00000001")]),
  ("parts that are apart", twoParts [lw a2 0 a1, sw a2 0 a0] [lw a2 0 a1, sw a2 4 a0],
    [(a0, 0x1000), (a1, 0x2000)], [(0x1004, "01 00 00 00")], [("memory at 0x00001004", "01", "00")]),
  ("a word of the stack frame that no store reached", inMemory (stack .scratch) [lw a0 (-4) sp] [addi a0 zero 0] []
    [.multipleOf sp 16],
    [(sp, 0x1010)], [(0x100c, "01 00 00 00")], [("a0", "0x00000001", "0x00000000")]),
  ("a stack frame at a part that counts", inMemory [wordAt a0, ⟨sp, -16, 16, .scratch⟩] [sw s0 (-4) sp] [] []
    [fourAt a0, fourAt sp],
    [(sp, 0x1010), (s0, 1), (a0, 0x100c)], [], [("memory at 0x0000100c", "01", "00")]),
  ("a fixed address", inMemory [⟨zero, 0x20000000, 8, .write⟩] [lui a5 0x20000000, sw a1 0 a5]
    [lui a5 0x20000000, sw a1 4 a5] [] [],
    [(a1, 1)], [], [("memory at 0x20000000", "01", "00"), ("memory at 0x20000004", "00", "01")]),
  ("a register that one side clears", inMemory (pair .read) [addi a1 zero 0] [],
    [(a0, 0x1000), (a1, 1)], [], [("a1", "0x00000000", "0x00000001")]),
  ("a return address that one side clears", inMemory (pair .read) [addi ra zero 0] [] [ra],
    [(ra, 8), (a0, 0x1000)], [], [("the return address", "0x00000000", "0x00000008")]),
  ("a register that a condition fixes", inMemory (pair .read) [lw a1 0 a0] [lw a1 4 a0] [] [.eq a0 0x40010000],
    [(a0, 0x40010000)], [(0x40010004, "01 00 00 00")], [("a1", "0x00000000", "0x00000001")]),
  ("nine or ten words up to the first zero", inMemory [⟨a0, 0, 40, .read⟩] (untilZero 10) (untilZero 9) [a0, a3, a5],
    [(a0, 0x1000)], [(0x1000, " ".intercalate (.replicate 10 "01 00 00 00"))], [("a4", "0x0000000a", "0x00000009")]),
  ("seven or eight bytes up to the first zero", inMemory (pair .read) (untilZeroByte 8) (untilZeroByte 7) [a0, a3, a5],
    [(a0, 0x1000)], [(0x1000, "01 01 01 01 01 01 01 01")], [("a4", "0x00000008", "0x00000007")]),
  ("an address from memory", inMemory (pair .read) [lw a1 0 a0, lw a2 0 a1] [lw a1 0 a0, lw a2 4 a1],
    [(a0, 0x1000)], [(0x1000, "00 10 00 00")], [("a2", "0x00001000", "0x00000000")]),
  ("an address in memory", inMemory (pair .write) [sw a0 0 a0] [sw zero 0 a0],
    [(a0, 0x1000)], [], [("memory at 0x00001001", "10", "00")]),
  ("the number of an addition with its other sign", inMemory (pair .read)
    [lw a1 0 a0, lui a2 0x12345000, add a1 a1 a2, bne a1 zero 8, addi a3 zero 1]
    [lw a1 0 a0, lui a2 0x12345000, add a1 a1 a2],
    [(a0, 0x1000)], [(0x1000, "00 b0 cb ed")], [("a3", "0x00000001", "0x00000000")]),
  ("a number in the sixth word", inMemory [⟨a0, 0, 24, .read⟩]
    [lw a1 0 a0, lw a1 4 a0, lw a1 8 a0, lw a1 12 a0, lw a1 16 a0, lw a1 20 a0, lui a2 0x12345000, bne a1 a2 8,
      addi a3 zero 1] [lw a1 20 a0, lui a2 0x12345000],
    [(a0, 0x1000)], [(0x1014, "00 50 34 12")], [("a3", "0x00000001", "0x00000000")]),
  ("eight words below zero", inMemory [⟨a0, 0, 32, .read⟩] (largest (lw a1 0 a0)) (largest (addi a1 zero 0)),
    [(a0, 0x1000)], [(0x1000, " ".intercalate (.replicate 8 "00 00 00 80"))], [("a1", "0x80000000", "0x00000000")]),
  ("a return address from memory", inMemory (stack .scratch) [lw ra (-4) sp] [] [ra] [.multipleOf sp 16],
    [(sp, 0x1010)], [(0x100c, "00 01 00 00")], [("the return address", "0x00000100", "0x00000000")]),
  ("a number that memory has to hold behind a zero", inMemory (pair .read)
    [lw a1 0 a0, bne a1 zero 20, lw a1 4 a0, lui a2 0x12345000, bne a1 a2 8, addi a3 zero 1]
    [lw a1 0 a0, bne a1 zero 12, lw a1 4 a0, lui a2 0x12345000],
    [(a0, 0x1000)], [(0x1004, "00 50 34 12")], [("a3", "0x00000001", "0x00000000")]),
  ("the first word that is not zero", inMemory [⟨a0, 0, 12, .read⟩]
    [lw a1 0 a0, bne a1 zero 16, lw a1 4 a0, bne a1 zero 8, lw a1 8 a0] [addi a1 zero 0],
    [(a0, 0x1000)], [(0x1000, "01 00 00 00")], [("a1", "0x00000001", "0x00000000")]),
  ("a part at an address that the code names", inMemory (pair .read) [lui a1 0x40010000, bne a0 a1 8, addi a2 zero 1]
    [lui a1 0x40010000], [(a0, 0x40010000)], [], [("a2", "0x00000001", "0x00000000")]),
  ("a register that points behind a part", inMemory (pair .read)
    [sub a2 a1 a0, addi a3 zero 8, bne a2 a3 8, addi a4 zero 1] [sub a2 a1 a0, addi a3 zero 8],
    [(a0, 0x1000), (a1, 0x1008)], [], [("a4", "0x00000001", "0x00000000")]),
  ("a word that points to another part", inMemory [⟨a0, 0, 4, .read⟩, ⟨zero, 0x20000000, 8, .read⟩]
    [lw a1 0 a0, lw a2 4 a1] [lw a1 0 a0, lw a2 0 a1],
    [(a0, 0x1000)], [(0x1000, "00 00 00 20"), (0x20000000, "01 00 00 00")], [("a2", "0x00000000", "0x00000001")])]

/-- Whether bits 4 to 7 of the word at `a0` are 6. No number in the code or in its first steps shows this. -/
private def hidden : Claim := inMemory [⟨a0, 0, 4, .read⟩]
  [lw a1 0 a0, slli a1 a1 24, lui a2 0x60000000, sub a1 a1 a2, lui a2 0x10000000, addi a3 zero 0,
    branch 7 a1 a2 8, addi a3 zero 1] [addi a3 zero 0] [a1, a2]

private def fortyTwice : List Word := (List.range 40).flatMap fun (k : Nat) => [lw a2 (4 * k) a0, lw a2 (4 * k) a0]

/-- Claims with a difference, and how many inputs without one the search may try before -/
private def soon : List (String × Claim × Nat) := [
  ("ten words without the last one", tenWords
    [addi a5 a0 36, addi a4 zero 0, lw a3 0 a0, addi a0 a0 4, add a4 a4 a3, bne a0 a5 (-12), addi a0 a4 0], 1),
  -- the fifth word is in none of the first runs
  ("the last word if there are five", inMemory [⟨a0, 0, 20, .read⟩]
    [addi a3 zero 5, bne a1 a3 8, lw a2 16 a0] [addi a3 zero 5, bne a1 a3 8, addi a2 zero 0], 250),
  -- only the third part is large enough, and the code does not calculate its address
  ("an address in memory that leads to another part", inMemory
    [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩, ⟨a4, 0, 12, .read⟩]
    [lw a3 0 a0, lw a2 4 a3] [lw a3 0 a0, lw a2 8 a3] [] [fourAt a0, fourAt a1, fourAt a4], 4000),
  ("two parts at addresses that conditions fix", inMemory [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩]
    [lw a2 0 a0] [lw a2 0 a1] [] [.eq a0 0x20000000, .eq a1 0x20000100], 5),
  ("a number that only random inputs have", hidden, 10000),
  -- 80 loads from 40 addresses, and one more unless the last word is zero
  ("a word after many loads of others", inMemory [⟨a0, 0, 164, .read⟩]
    (fortyTwice ++ [addi a3 zero 0, beq a2 zero 20, lw a4 160 a0, addi a5 zero 77, bne a4 a5 8, addi a3 zero 1])
    (fortyTwice ++ [addi a3 zero 0]) [a4, a5], 20000),
  -- no run with 0 in `a2` comes to a load, and 1 is not allowed
  ("a copy between parts that overlap, behind an even number", inMemory
    [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .write⟩]
    [beq a2 zero 20, lw a5 0 a0, sw a5 0 a1, lw a4 4 a0, sw a4 4 a1]
    [beq a2 zero 20, lw a5 0 a0, lw a4 4 a0, sw a5 0 a1, sw a4 4 a1] []
    [fourAt a0, fourAt a1, .multipleOf a2 2], 1000)]

/-- Claims, an input that shows a difference, and what it becomes -/
private def simpler : List (String × Claim × Input × Input) := [
  ("smaller numbers in registers and in memory",
    inMemory [⟨a0, 0, 40, .read⟩] (sumWithout 0) (sumWithout 1) [a0, a1, a3],
    made [(a0, 0x2340), (a1, 5)] [(0x2340, "07 00 00 00 08 00 00 00 09 00 00 00 0a 00 00 00 0b 00 00 00")],
    made [(a0, 0x1000), (a1, 1)] [(0x1000, "01 00 00 00")]),
  ("a word with bits that do not count", hidden,
    made [(a0, 0x1000)] [(0x1000, "65 0c 34 12")], made [(a0, 0x1000)] [(0x1000, "60 00 00 00")]),
  ("a number that can be smaller once memory holds less", inMemory (pair .read)
    [lw a2 0 a0, bge a2 a1 8, addi a3 zero 1] [lw a2 0 a0],
    made [(a0, 0x1000), (a1, 100)] [(0x1000, "32 00 00 00")], made [(a0, 0x1000), (a1, 1)] []),
  ("parts that have to overlap", inMemory [⟨a0, 0, 8, .write⟩, ⟨a1, 0, 8, .read⟩] readBoth inTurn [a2, a3]
      [fourAt a0, fourAt a1],
    made [(a0, 0x5014), (a1, 0x5010)] [(0x5010, "01 00 00 00 02 00 00 00 03 00 00 00")],
    made [(a0, 0x1004), (a1, 0x1000)] [(0x1004, "01 00 00 00")]),
  ("parts that overlap and do not have to", inMemory [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩] [lw a2 0 a0, lw a3 0 a1]
      [lw a2 0 a0, addi a3 zero 0] [] [fourAt a0, fourAt a1],
    made [(a0, 0x1000), (a1, 0x1004)] [(0x1004, "07 00 00 00")],
    made [(a0, 0x1000), (a1, 0x2000)] [(0x2000, "01 00 00 00")]),
  ("a return address that is no multiple of four", inMemory (pair .read) [lw a2 0 a0] [addi a2 zero 0],
    made [(ra, 0x80000002), (a0, 0x1000)] [(0x1000, "03 00 00 00")], made [(a0, 0x1000)] [(0x1000, "01 00 00 00")]),
  ("3200 words of which the last one counts", inMemory [⟨a0, 0, 12800, .read⟩] manyLoads
      (manyLoads ++ [addi a3 zero 0]) [a0, a5],
    { registers := [(a0, 0x1000#32)],
      bytes := (List.range 12800).map fun i => (0x1000#32 + .ofNat 32 i, .ofNat 8 (i ||| 1)) },
    made [(a0, 0x1000)] [(0x41fc, "01 00 00 00")])]

/-- Claims without a difference, and what is true of the runs -/
private def same : List (String × Claim × (Search.Trials Input → Bool)) := [
  ("a store that does not count", inMemory (stack .scratch) [sw a1 (-4) sp] [] [] [.multipleOf sp 16],
    fun t => t.late == 0 && t.outside == 0),
  ("copies between parts that are apart", twoParts readBoth inTurn [a2, a3], fun t => t.late == 0 && t.outside == 0),
  ("what is there is stored again", inMemory (pair .write) [lw a2 0 a0, sw a2 0 a0] [lw a2 0 a0],
    fun t => t.late == 0 && t.outside == 0),
  -- both sides load behind the part unless `a1` is zero
  ("another address for all inputs but one", inMemory (pair .read) [beq a1 zero 8, lw a2 8 a0]
    [beq a1 zero 8, lw a2 8 a0], fun t => t.late == 0 && t.outside > 0),
  -- both sides have no end unless the word at `a0` is zero
  ("a loop without an end for all inputs but one", inMemory (pair .read) [lw a1 0 a0, beq a1 zero 8, beq zero zero 0]
    [lw a1 0 a0, beq a1 zero 8, beq zero zero 0], fun t => t.late > 0 && t.outside == 0)]

/-! ## Numbers that meet the conditions about their register -/

private def limited : Claim := inMemory (pair .read) [] [] []
  [.multipleOf a1 48, .below a1 200, .below a2 10, .multipleOf a3 4, .below a4 1]

/-- Numbers that a condition rules out, but were changed to others that it rules out, and other changed ones -/
private def misfits : List String :=
  [a1, a2, a3, a4, a5].flatMap fun reg =>
    let meets (value : Word) := decide (limited.Meets fun r => if r = reg then value else 0)
    [0, 1, 9, 10, 47, 48, 96, 191, 192, 200, 240, 0x7fffffff, 0xffffffff].filterMap fun value =>
      let fitted := MemoryDifferent.fit limited reg value
      if meets fitted && (fitted == value || !meets value) then none
      else some s!"{reg.toNat}: {value.toNat} becomes {fitted.toNat}"

/-- Registers whose first number is not the least one above 0 that the conditions allow, or 0 if they allow no other -/
private def notLeast : List String :=
  [(a1, 48), (a2, 1), (a3, 4), (a4, 0), (a5, 1)].filterMap fun (reg, right) =>
    let least := MemoryDifferent.least limited reg
    if least = .ofNat 32 right then none else some s!"{reg.toNat}: {least.toNat}"

/-! ## Parts of memory far from each other -/

/-- Parts that begin before their register, that are large, that need a certain multiple, or that cannot move -/
private def manyParts : Claim :=
  inMemory [⟨a0, -36, 44, .read⟩, ⟨a1, 4, 0x1800, .read⟩, ⟨a2, 0, 0x2000, .read⟩, ⟨a4, 0, 8, .read⟩,
    ⟨zero, 0x2000, 0x1000, .read⟩, ⟨zero, 0x3000, 0x1000, .read⟩] [] [] []
    [.multipleOf a0 4, .multipleOf a1 0x300, .multipleOf a2 2, .eq a4 0x7000#32]

/-- All parts at the lowest addresses that the conditions allow -/
private def close : Input := { registers := [(a4, 0x7000#32)] }

/-! ## Made-up code -/

/-- One of these, by chance -/
private def pick {α : Type} [Inhabited α] (list : List α) : StateM StdGen α :=
  modifyGet fun g =>
    let (n, g) := randNat g 0 (list.length - 1)
    (list.getD n default, g)

/-- Three parts of memory, of which the code may write two. Only the first one has to be the same at the end. -/
private def threeParts : List Part := [⟨a0, -4, 12, .write⟩, ⟨a1, 0, 8, .read⟩, ⟨sp, -8, 8, .scratch⟩]

/--
An instruction with so many others behind it. Most loads and stores stay in the three parts, and few do not.
Branches lead forward.
-/
private def madeUpInstruction (behind : Nat) : StateM StdGen Word := do
  let reg := pick [zero, a2, a3, a4, a5]
  let place (size : Nat) (bases : List (Reg × Int × Nat)) : StateM StdGen (Reg × Int) := do
    let (base, first, bytes) ← pick bases
    if (← pick (List.range 30)) = 0 then return (base, ← pick [-12, -5, -3, -1, 1, 2, 3, 6, 8, 12])
    return (base, first + size * (← pick (List.range (bytes / size)) : Nat))
  let loads := place (bases := [(a0, -4, 12), (a1, 0, 8), (sp, -8, 8)])
  let stores := place (bases := [(a0, -4, 12), (sp, -8, 8)])
  match ← pick (List.range 12) with
  | 0 => return addi (← reg) (← reg) (← pick [-1, 1, 4, 0x7f])
  | 1 => return add (← reg) (← reg) (← reg)
  | 2 => return slli (← reg) (← reg) (← pick [1, 2, 8, 24])
  | 3 | 4 =>
    let to := 4 * (1 + (← pick (List.range (min 3 (behind + 1)))) : Nat)
    return branch (← pick [0, 1, 5]) (← reg) (← reg) to
  | 5 => let (base, offset) ← loads 1; return (← pick [lb, lbu]) (← reg) offset base
  | 6 => let (base, offset) ← loads 2; return (← pick [lh, lhu]) (← reg) offset base
  | 7 | 8 => let (base, offset) ← loads 4; return lw (← reg) offset base
  | 9 => let (base, offset) ← stores 1; return sb (← reg) offset base
  | 10 => let (base, offset) ← stores 2; return sh (← reg) offset base
  | _ => let (base, offset) ← stores 4; return sw (← reg) offset base

/-- Made-up code, and the same with another instruction at one place. -/
private def madeUpClaim : StateM StdGen Claim := do
  let length := 10
  let left ← (List.range length).mapM fun i => madeUpInstruction (length - 1 - i)
  let at' ← pick (List.range length)
  let right := left.set at' (← madeUpInstruction (length - 1 - at'))
  return inMemory threeParts left right (← pick [[], [a2, a3], [a2, a3, a4, a5]]) [fourAt a0, fourAt a1, fourAt sp]

/-- Memory that is full of numbers around the three parts, which can have bytes in common. -/
private def madeUpInput : StateM StdGen Input := do
  let value := pick [0#32, 1#32, 2#32, 0x80#32, 0xff#32, 0x8000#32, 0x12345678#32, 0xffffffff#32]
  let places := [0x1000#32, 0x1004#32, 0x1008#32, 0x100c#32, 0x2000#32]
  let bytes ← ([0x0ff8, 0x1ff8].flatMap fun first => List.range' first 32).mapM fun address =>
    return (BitVec.ofNat 32 address, BitVec.ofNat 8 (← pick (List.range 256)))
  return {
    registers := [(sp, ← pick places), (a0, ← pick places), (a1, ← pick places),
      (a2, ← value), (a3, ← value), (a4, ← value), (a5, ← value)]
    bytes }

/-- What is wrong with a fast run of this code, compared with one in the model. -/
private def wrongRun (code : List Encoded) (c : Claim) (input : Input) : Option String := do
  let parts := c.parts input.regs
  let start : Fast.Memory := { parts, first := fun address => readMem input.mem address 4 }
  let run (limit : Nat) := (Fast.Side.of code).run limit (Fast.valuesOf input) start
  match run code.length, runInModel code parts code.length 0 input.state with
  | .outside _, none => none
  | .returned registers memory steps, some e =>
    if (List.range 32).any fun i => Fast.get registers (.ofNat 5 i) != read e.regs (.ofNat 5 i) then
      some "a register has another number"
    else if parts.any fun part => (List.range part.size).any fun i =>
        let address := part.base + .ofNat 32 i
        memory.load address 1 != (e.mem address).setWidth 32 then some "a byte has another number"
    else if !(run (steps - 1) matches .late _) || !(run steps matches .returned ..) ||
        (runInModel code parts (steps - 1) 0 input.state).isSome then some "it takes another number of steps"
    else none
  | .late _, _ => some "it does not get to the end"
  | .outside _, some _ => some "it stops at a load or store that is allowed"
  | .returned .., none => some "it goes on after a load or store that is not allowed"

/-- What is wrong with the comparison of both sides, or with the simpler input. -/
private def wrongComparison (c : Claim) (input : Input) : Option String := do
  let expected := differing c input
  let ends (code : List Encoded) := runInModel code (c.parts input.regs) 1000 0 input.state
  let rows : List (String × String × String) := match ends c.left, ends c.right with
    | some a, some b =>
      (expected.registers.map fun reg =>
        (ClaimFile.regName reg, s!"0x{(a.regs reg).toHex}", s!"0x{(b.regs reg).toHex}")) ++
      expected.bytes.map fun address => (s!"0x{address.toHex}", (a.mem address).toHex, (b.mem address).toHex)
    | _, _ => []
  -- what the command line says, with every byte by itself
  let said := (Cli.differences c input).flatMap fun (place, left, right) =>
    if !place.startsWith "memory at " then [(place, left, right)]
    else
      let first := (ClaimFile.number (place.drop 10).toString).toOption.getD 0#32
      ((left.splitOn " ").zip (right.splitOn " ")).zipIdx.map fun ((l, r), i) =>
        (s!"0x{(first + .ofNat 32 i).toHex}", l, r)
  if said != rows then some s!"the command line says {repr (Cli.differences c input)}"
  else match Different.simplify c input with
    | none => if differs c input then some "a difference is not seen" else none
    | some simple =>
      if !differs c simple then some s!"{repr simple} shows no difference"
      else if (Cli.differences c simple).isEmpty then some s!"the command line does not take {repr simple}"
      else match MemoryDifferent.ends c simple 1000 with
        | none => some "the simpler input has no end"
        | some (steps, place) =>
          if !shows c simple.state steps place then some s!"the proof would fail for {repr simple}"
          else if shows c simple.state (steps - 1) place then some "one step less is enough"
          else none

/-- The checks for one made-up claim, with a few inputs -/
private def madeUp (seed : Nat) : StateM StdGen (List Result × Nat × Nat) := do
  let c ← madeUpClaim
  let mut results := []
  let mut ended := 0
  let mut found := 0
  for i in [0:4] do
    let input ← madeUpInput
    let label (reason : Option String) := s!"made-up code {seed}, input {i}: {reason.getD ""}"
    for code in [c.left, c.right] do
      let reason := wrongRun code c input
      results := check (label reason) reason.isNone :: results
      if (runInModel code (c.parts input.regs) 100 0 input.state).isSome then ended := ended + 1
    let reason := wrongComparison c input
    results := check (label reason) reason.isNone :: results
    if differs c input then found := found + 1
  return (results, ended, found)

/-! ## Inputs in a certificate -/

private def written : List (Input × String) := [
  ({}, "{}"),
  ({ registers := [(a0, 0x1000#32)] }, "{\"a0\":\"0x00001000\"}"),
  ({ registers := [(a0, 0x1000#32), (a1, 5#32)],
     bytes := [(0x1003#32, 0x0f#8), (0x1004#32, 0xf0#8), (0x2000#32, 1#8)] },
    "{\"a0\":\"0x00001000\",\"a1\":\"0x00000005\",\"memory\":{\"0x00001003\":\"0f f0\",\"0x00002000\":\"01\"}}"),
  -- a row that is longer than a word
  ({ bytes := (List.range 6).map fun i => (0x1001#32 + .ofNat 32 i, .ofNat 8 (i + 1)) },
    "{\"memory\":{\"0x00001001\":\"01 02 03 04 05 06\"}}")]

/-- Inputs that are not written like that, and what is wrong with them -/
private def misread : List (String × String) := [
  ("{\"memory\": {\"0x1000\": \"1\"}}", "'1' is not a byte such as 0f"),
  ("{\"memory\": {\"0x1000\": \"0g\"}}", "'0g' is not a byte such as 0f"),
  ("{\"memory\": {\"0x1000\": \"001\"}}", "'001' is not a byte such as 0f"),
  ("{\"memory\": {\"0x1000\": \"01  02\"}}", "'' is not a byte such as 0f"),
  ("{\"memory\": {\"0x1000\": \"\"}}", "'' is not a byte such as 0f"),
  ("{\"memory\": {\"a0\": \"01\"}}", "a0"),
  ("{\"memory\": \"01\"}", "object"),
  ("{\"memory\": {\"0x1000\": 1}}", "a string is needed")]

/-- Inputs for a claim that stores `a1` or `a2` at `a0`, with `a1` below 8, and whether they show the difference -/
private def proposed : List (String × Input × Bool) := [
  ("another number", { registers := [(a0, 0x1000#32), (a1, 1#32)] }, true),
  ("the same number", { registers := [(a0, 0x1000#32), (a1, 1#32), (a2, 1#32)] }, false),
  ("a number that is there already", { registers := [(a0, 0x1000#32), (a1, 1#32)], bytes := [(0x1000#32, 1#8)] }, true),
  ("the last number that the condition allows", { registers := [(a0, 0x1000#32), (a1, 7#32)] }, true),
  ("a number that the condition does not allow", { registers := [(a0, 0x1000#32), (a1, 8#32)] }, false),
  ("a register twice", { registers := [(a0, 0x1000#32), (a1, 1#32), (a1, 2#32)] }, false),
  ("a byte twice", { registers := [(a0, 0x1000#32), (a1, 1#32)], bytes := [(0x1001#32, 1#8), (0x1001#32, 2#8)] },
    false),
  ("an address that is not a multiple of four", { registers := [(a0, 0x1002#32), (a1, 1#32)] }, false)]

def suite : Suite where
  name := "search for differences in memory"
  run _ := do
    let found := different.map fun (label, c, registers, rows, places) => do
      let some simple := (← Different.find c 60000).input | return check s!"{label} is found" false
      IO.FS.withTempDir fun dir => do
        let proof ← Different.prove (← Workshop.setUp dir c) simple 120
        return .all [
          check s!"{label}: {Show.input c simple}" (simple == made registers rows),
          check s!"{label}: {repr (Cli.differences c simple)}" (Cli.differences c simple == places),
          check s!"{label} has a proof" (proof matches .ok _)]
    let notFound := same.map fun (label, c, right) => do
      let t ← Different.find c 300
      -- in the model these inputs have no end either
      let stuck := (t.lateInput.toList ++ t.outsideInput.toList).all fun input =>
        [c.left, c.right].any fun code => (runInModel code (c.parts input.regs) 5000 0 input.state).isNone
      return check s!"{label} is no difference: {t.input.map (Show.input c)}. {Different.text t}"
        (t.input.isNone && t.same > 0 && right t && stuck && t.lateInput.isSome == (t.late > 0) &&
          t.outsideInput.isSome == (t.outside > 0))
    let foundSoon := soon.map fun (label, c, most) => do
      -- the number of runs counts, so a busy computer gets more time than the search needs
      let t ← Different.find c 60000
      return check s!"{label} is found after {t.same + t.outside} runs without a difference" <|
        t.input.isSome && t.same + t.outside ≤ most
    let claims := ((List.range 400).mapM madeUp |>.run (mkStdGen 1)).1
    let ended := (claims.map (·.2.1)).sum
    let seen := (claims.map (·.2.2)).sum
    -- `sb a2, 1(a0); sh a2, 2(a0)`
    let bytes := storedBy [sb a2 1 a0, sh a2 2 a0, ret] [⟨0x1000#32, 8, true⟩] 100 0
      ({ registers := [(a0, 0x1000#32)] } : Input).state
    let c := inMemory (pair .write) [sw a1 0 a0] [sw a2 0 a0] [] [fourAt a0, .below a1 8#32]
    let far := MemoryDifferent.apart manyParts close
    let places := (manyParts.parts far.regs).map fun part => (part.base.toNat, part.base.toNat + part.size)
    return .all <| [
      check s!"the bytes that a run stores to: {bytes}" (bytes == [0x1001#32, 0x1002#32, 0x1003#32]),
      check s!"numbers that do not meet the conditions, or need no change: {misfits}" misfits.isEmpty,
      check s!"first numbers that are not the least above 0: {notLeast}" notLeast.isEmpty,
      check s!"parts far from each other: {places}" <|
        decide (places.Pairwise fun one other => one.2 ≤ other.1 ∨ other.2 ≤ one.1) && places.all (0x1000 ≤ ·.1) &&
          decide (manyParts.Meets far.regs) && [a0, a1, a2].all fun reg => (far.regs reg).toNat % 16 == 0,
      check "parts stay where they are if a condition does not allow a place far from the others" <|
        MemoryDifferent.apart { manyParts with assume := .below a0 0x100 :: manyParts.assume } close == close,
      check s!"{ended} runs of made-up code and {seen} differences" (ended > 1000 && seen > 200),
      ← sideBySide (found ++ notFound ++ foundSoon),
      check "an input without a difference does not become another one" <|
        MemoryDifferent.simplify (inMemory (pair .read) [lw a2 0 a0] [addi a2 zero 0])
          (made [(a0, 0x1000)] []) == none] ++
      simpler.map (fun (label, c, input, right) =>
        let simple := MemoryDifferent.simplify c input
        check s!"{label}: {simple.map (Show.input c)}" (simple == some right)) ++
      claims.flatMap (·.1) ++
      written.map (fun (input, text) => check s!"{text}: {(Certificate.inputJson input).compress}" <|
        (Certificate.inputJson input).compress == text &&
          ((Json.parse text).bind Certificate.readInput).toOption == some input) ++
      misread.map (fun (text, reason) => match (Json.parse text).bind Certificate.readInput with
        | .ok input => check s!"{text} is read as {repr input}" false
        | .error e => check s!"{text}: {e}" (e.contains reason)) ++
      proposed.map fun (label, input, right) =>
        check s!"an input with {label}: {repr (Cli.differences c input)}" (!(Cli.differences c input).isEmpty == right)

end Tests.MemoryDifferent
