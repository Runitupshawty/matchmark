/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Cells

/-!
# Loads and stores whose address depends on the input

Made-up code that takes numbers from a table and puts others there runs in the model and through the clauses. Then
come the tables that the search finds, and proofs about code that uses them.
-/

set_option autoImplicit false

namespace Tests.Tables

open Matchmark Matchmark.Prove Matchmark.Prove.Sat RV32 Samples Place Code Cells

/-! ## The clauses against the model -/

/-- Some words of memory from `a0 + first` on, each as a word or as four bytes -/
private structure Area where
  first : Int
  words : List Bool

private def Area.part (a : Area) : Part := ⟨a0, .ofInt 32 a.first, 4 * a.words.length, .write⟩

private def Area.cells (a : Area) : List Cell :=
  let cells := a.words.zipIdx.flatMap fun (word, j) =>
    let offset : Word := .ofInt 32 (a.first + 4 * j)
    if word then [wordAt a0 offset] else (List.range 4).map fun k => byteAt a0 (offset + .ofNat 32 k)
  cells.mergeSort fun one other => one.order ≤ other.order

private def areas : List Area := [
  ⟨0, [true]⟩, ⟨0, [true, true]⟩, ⟨-8, [true, true, true]⟩, ⟨4, .replicate 5 true⟩, ⟨-16, .replicate 8 true⟩,
  ⟨0, [false]⟩, ⟨-4, [false, false, false]⟩, ⟨8, [true, false, true, false, false]⟩]

/-- `t0 = a0 + a1; t1 = a0 + a2` and three loads and stores there, each with the size of its number. -/
private def madeUp (a : Area) (seed : Nat) : List Encoded × List Table := Id.run do
  let mut g := mkStdGen seed
  let mut code := [add t0 a0 a1, add t1 a0 a2]
  let mut tables := []
  let small := a.words.all (!·)
  for _ in [0:3] do
    let (kind, g1) := randNat g 0 (if small then 7 else 1)
    let (x, g2) := randNat g1 0 3
    let (base, g3) := randNat g2 0 1
    let (more, g4) := randNat g3 0 2
    g := g4
    let use := [lw, sw, lb, lbu, sb, lh, lhu, sh].getD kind lw
    let size : Nat := if kind < 2 then 4 else if kind < 5 then 1 else 2
    let count := 4 * a.words.length / size
    tables := tables ++ [⟨code.length, a0, .ofInt 32 a.first, count⟩]
    code := code ++ [use ([a3, a4, a5, zero].getD x zero) (a.first + size * more) (if base = 0 then t0 else t1)]
  return (code ++ [ret], tables)

/--
What is wrong with the rows and clauses for this code, compared with a run in the model. If the run gets to an
address outside of the table, or to one between two numbers, the clauses have to say that it is nowhere.
-/
private def wrong (a : Area) (code : List Encoded) (tables : List Table) (seed : Nat) : Option String := Id.run do
  let c : Claim := { left := [], right := [], assume := [.multipleOf a0 4], mayDiffer := [], memory := [a.part] }
  let cells := a.cells
  let l := { layout c cells with tables }
  let bytes := byteRows 32 cells
  let some after := (Paths.start code (Sat.start l.width c.assume bytes) (ownBytes bytes .empty)).bind
    (·.follow code (lines code) l none 100) | return some "gives up"
  let number (i : Nat) : Nat := (seed + i) * 2654435761 % 2 ^ 32
  -- the bytes before the first number and behind the last one get their turn as well
  let far (i : Nat) : Nat :=
    let any := number i / 256 % (4 * a.words.length + 6)
    if number i / 16 % 8 = 0 then any else if any % 4 = 1 && number i / 16 % 4 = 1 then any else any / 4 * 4
  let start : List Word := (List.range 32).map fun i =>
    if i = 0 then 0#32 else if i = 10 then .ofNat 32 (4 * number i)
    else if i = 11 || i = 12 then .ofNat 32 (far i) - (if number i / 16 % 16 = 5 then 4 else 0)
    else .ofNat 32 (number i)
  let words : List Word := cells.zipIdx.map fun (cell, j) =>
    .ofNat 32 (if cell.word then number (32 + j) else number (32 + j) / 2 ^ 24)
  let r : Regs := fun i => start.getD i.toNat 0#32
  let all ← match numbers after (start ++ words).toArray
      (after.places.flatMap fun p => (List.range l.width).map p.row) with
    | .ok all => pure all
    | .error e => return some e
  let rows (q : Nat) : Word := all.getD q 0#32
  let [p] := after.places.filter (·.guard.eval rows) | return some "not one guard is one"
  let mem := memoryWith r (cells.zip words)
  let some e := runInModel code (c.parts r) 100 0 ⟨r, mem⟩ |
    return if p.index = nowhere code then none else some "the model does not return"
  if p.index != code.length then return some "the model returns"
  for i in [0:32] do
    if rows (p.row i) != read e.regs (.ofNat 5 i) then return some s!"register {i} has another number"
  for (cell, j) in cells.zipIdx do
    if rows (p.row (32 + j)) != readMem e.mem (cell.address r) cell.size then
      return some s!"{cell.text} has another number"
  return none

/-- Whether a proof can follow `lw a2, 0(a1)` or `sw a2, 0(a1)` with this table and these cells -/
private def follows (word : Word) (t : Table) (cells : List Cell) (access : Access := .write) : Bool :=
  let plan : Sat.Plan := { steps := [2], tables := [t] }
  (Sat.problem (inMemory (pair access) [word] [word]) cells plan plan).isSome

private def table (index count : Nat) (reg : Reg := a0) (first : Word := 0) : Table := { index, reg, first, count }

/-- A load or store, its table, the cells, how the claim lets code use the two words, and whether that is followed -/
private def withTables : List (Word × Table × List Cell × Access × Bool) :=
  let both := [wordAt a0 0, wordAt a0 4]
  [(lw a2 0 a1, table 0 2, both, .read, true), (sw a2 0 a1, table 0 2, both, .write, true),
    (lw a2 0 a1, table 0 1, both, .read, true), (lw a2 0 a1, table 0 1 a0 4, both, .read, true),
    -- a table for another instruction, one without numbers, and one with a number that has no cell
    (lw a2 0 a1, table 1 2, both, .read, false), (lw a2 0 a1, table 0 0, both, .read, false),
    (lw a2 0 a1, table 0 3, both, .read, false), (lw a2 0 a1, table 0 2, [wordAt a0 0], .read, false),
    (lw a2 0 a1, table 0 2 a0 4, both, .read, false), (lw a2 0 a1, table 0 2 a3, both, .read, false),
    (lw a2 0 a1, table 0 (2 ^ 32), both, .read, false),
    -- what the claim does not allow, and bytes of a word
    (sw a2 0 a1, table 0 2, both, .read, false), (lw a2 0 a1, table 0 3, both ++ [wordAt a0 8], .read, false),
    (lbu a2 0 a1, table 0 2, both, .read, false), (sh a2 0 a1, table 0 2, both, .write, false),
    (lbu a2 0 a1, table 0 2, [byteAt a0 0, byteAt a0 1], .read, true),
    (lhu a2 0 a1, table 0 2, [byteAt a0 0, byteAt a0 1], .read, false),
    (sh a2 0 a1, table 0 1, [byteAt a0 0, byteAt a0 1], .write, true)]

/-! ## The tables that the search finds -/

/-- So many numbers of this size from `a0` on, with an index in `a1` that is below `limit` -/
private def lookups (count limit : Nat) (left right : List Word) (size : Nat := 4) (access : Access := .read) : Claim :=
  inMemory [⟨a0, 0, count * size, access⟩] left right [a1, a2, a4, a5, t0, t1]
    [fourAt a0, .below a1 (.ofNat 32 limit)]

/-- `slli a5, a1, 2; add a5, a5, a0; lw a0, 0(a5)` -/
private def element : List Word := [slli a5 a1 2, add a5 a5 a0, lw a0 0 a5]

/-- Code, the parts of memory that it may use, and its tables. `a1` is 1 in one run and 0 in another. -/
private def found : List (String × List Part × List Word × List Table) :=
  let four : List Part := [⟨a0, 0, 16, .write⟩]
  [("one load", four, element, [table 2 4]),
    ("a known address", four, [lw a5 4 a0], []),
    ("a part that starts and ends inside a word", [⟨a0, -2, 13, .read⟩], element, [table 2 2]),
    ("halfwords in the same part", [⟨a0, -2, 13, .read⟩], [slli a5 a1 1, add a5 a5 a0, lh a0 0 a5],
      [table 2 6 a0 (-2)]),
    ("a fixed address", [⟨zero, 0x1000, 8, .read⟩], [slli a5 a1 2, lui a4 0x1000, add a5 a5 a4, lw a0 0 a5],
      [table 3 2 zero 0x1000]),
    ("a store and a load", four, [slli a5 a1 2, add a5 a5 a0, sw a2 4 a5, lbu a0 8 a5], [table 2 4, table 3 16]),
    ("a store where two parts have bytes in common", ⟨a0, 0, 32, .read⟩ :: four,
      [slli a5 a1 2, add a5 a5 a0, sw a2 0 a5], [table 2 4]),
    -- three rounds
    ("a loop", four, [slli a5 a1 2, add a5 a5 a0, addi a4 a5 12, lw a3 0 a5, addi a5 a5 4, bne a5 a4 (-8)],
      [table 3 4]),
    ("more loads than other things that a plan can have", four,
      [slli a5 a1 2, add a5 a5 a0] ++ .replicate 40 (lw a4 0 a5), (List.range 40).map fun k => table (k + 2) 4),
    ("as many numbers as there may be", [⟨a0, 0, tableLimit, .read⟩], [add a5 a1 a0, lbu a0 0 a5],
      [table 1 tableLimit])]

/-- Parts of memory and code for which there is no plan, and what the reason says -/
private def notFound : List (String × List Part × List Word × String) :=
  let four (access : Access) : Part := ⟨a0, 0, 16, access⟩
  let otherPart := "whose address is not in the same part of memory in every run. Matchmark cannot prove that such " ++
    "code does the same."
  [("more numbers than there may be", [⟨a0, 0, tableLimit + 1, .read⟩], [add a5 a1 a0, lbu a0 0 a5],
      "all other registers 0, all memory 0, the left code gets to instruction 2, 0007c503, which chooses between 257 " ++
        "numbers in memory. Matchmark goes through at most 256."),
    ("an address between two numbers", [four .read], [add a5 a1 a0, lw a0 0 a5],
      "the left code gets to instruction 2, 0007a503, which loads from the four bytes at a0 + 1, and no condition " ++
        "says that this is a multiple of 4."),
    ("an address behind the table", [four .read], [slli a5 a1 4, add a5 a5 a0, lw a0 0 a5],
      "the left code gets to instruction 3, 0007a503, which loads from 0x00001010, and the claim names no part of " ++
        "memory that has all of these bytes."),
    ("a byte behind the table", [four .write], [slli a5 a1 4, add a5 a5 a0, sb a0 0 a5],
      "the left code gets to instruction 3, 00a78023, which stores to 0x00001010, and the claim names no part of " ++
        "memory that has this byte."),
    ("a store to a table to read", [four .read], [slli a5 a1 2, add a5 a5 a0, sw a2 0 a5],
      "which stores to the four bytes at a0, which the claim only lets the code read."),
    ("two parts, and the address decides which", [⟨zero, 0x1000, 16, .read⟩, ⟨zero, 0x2000, 16, .read⟩],
      [slli a5 a1 12, lui a4 0x1000, add a5 a5 a4, lw a0 0 a5],
      otherPart),
    ("two parts, one right behind the other", [four .read, ⟨a0, 16, 16, .read⟩],
      [slli a5 a1 4, add a5 a5 a0, lw a0 0 a5], otherPart)]

private def plans (memory : List Part) (code : List Word) : Except String Sat.Plans :=
  Sat.plans (inMemory memory code []) <|
    [0, 1].map fun i => { registers := [(a0, 0x1000#32), (a1, i)] }

/-! ## Proofs -/

/-- The same element, with its address calculated in another way -/
private def element' : List Word := [add a1 a1 a1, add a1 a1 a1, add a1 a0 a1, lw a0 0 a1]

/-- `buffer[i] = x; return buffer[j]`, with `i` in `a1`, `j` in `a2` and `x` in `a3` -/
private def storeAndLoad : List Word :=
  [slli a4 a1 2, add a4 a4 a0, sw a3 0 a4, slli a5 a2 2, add a5 a5 a0, lw a0 0 a5]

/-- `old = buffer[j]; buffer[i] = x; return i == j ? x : old`, or `i != j` if `kind` is 0 -/
private def chosen (kind : Nat) : List Word :=
  [slli a5 a2 2, add a5 a5 a0, lw a5 0 a5, branch kind a1 a2 8, addi a5 a3 0, slli a4 a1 2, add a4 a4 a0, sw a3 0 a4,
    addi a0 a5 0]

private def buffer (left right : List Word) (count : Nat := 5) : Claim :=
  let c := lookups count count left right 4 .write
  { c with assume := .below a2 (.ofNat 32 count) :: c.assume }

/-- Exchanges two elements, with the two stores in one of two orders. -/
private def exchange (first : Bool) : List Word :=
  let stores := [sw t1 0 a4, sw t0 0 a5]
  [slli a4 a1 2, add a4 a4 a0, slli a5 a2 2, add a5 a5 a0, lw t0 0 a4, lw t1 0 a5] ++
    if first then stores else stores.reverse

/-- `table[a1 & 3] + table[a1 >> 2 & 3] + …`, two rounds in a loop, against the same without one -/
private def inLoop : List Word × List Word :=
  ([addi a5 zero 2, addi a2 zero 0, andi t0 a1 3, slli t0 t0 2, add t0 t0 a0, lw t0 0 t0, add a2 a2 t0, srli a1 a1 2,
      addi a5 a5 (-1), bne a5 zero (-28), addi a0 a2 0],
    [andi t0 a1 3, slli t0 t0 2, add t0 t0 a0, lw t0 0 t0, andi t1 a1 12, add t1 t1 a0, lw t1 0 t1, add a0 t1 t0])

private def proved : List (String × Claim) := [
  ("an element of 16 words", lookups 16 16 element element'),
  ("an element of a table of three words", lookups 3 3 element element'),
  ("an index with all but its lowest bits left out", { lookups 16 16 (andi a1 a1 15 :: element)
    [slli a1 a1 2, andi a1 a1 60, add a1 a1 a0, lw a0 0 a1] with assume := [fourAt a0] }),
  ("a byte with its sign", lookups 16 16 [add a0 a0 a1, lb a0 0 a0]
    [add a5 a1 a0, lbu a0 0 a5, slli a0 a0 24, srai a0 a0 24] 1),
  ("a halfword and its two bytes", lookups 7 7 [slli a1 a1 1, add a0 a0 a1, lhu a0 0 a0]
    [slli a1 a1 1, add a1 a1 a0, lbu a4 1 a1, lbu a5 0 a1, slli a4 a4 8, or' a0 a4 a5] 2),
  ("a store and a load", buffer storeAndLoad (chosen 1)),
  ("two elements that change places", buffer (exchange true) (exchange false)),
  ("a loop", { lookups 4 4 inLoop.1 inLoop.2 with assume := [fourAt a0] }),
  ("a buffer of the function", inMemory [⟨sp, -16, 16, .scratch⟩]
    [andi a1 a1 3, slli a1 a1 2, add a1 a1 sp, sw a0 (-16) a1, lw a0 (-16) a1] [] [a1] [.multipleOf sp 16]),
  ("elements of two tables", inMemory [⟨a0, 0, 16, .read⟩, ⟨a2, 0, 8, .read⟩]
    (andi a4 a1 1 :: slli a4 a4 2 :: add a4 a4 a2 :: lw a4 0 a4 :: element ++ [add a0 a0 a4])
    (element ++ [andi a4 a1 1, slli a4 a4 2, add a4 a4 a2, lw a4 0 a4, add a0 a4 a0]) [a4, a5]
    [fourAt a0, fourAt a2, .below a1 4]),
  -- one side compares pointers, and the other one the index
  ("the sum of up to three bytes", { lookups 3 4
    [add a1 a1 a0, addi a5 zero 0, beq a0 a1 20, lbu t0 0 a0, addi a0 a0 1, add a5 a5 t0, bne a0 a1 (-12), addi a0 a5 0]
    [addi a5 zero 0, beq a1 zero 28, addi t1 zero 0, add t0 t1 a0, lbu t0 0 t0, add a5 a5 t0, addi t1 t1 1,
      branch 6 t1 a1 (-16), addi a0 a5 0] 1 with }),
  -- the index is in memory, and so is the table behind it
  ("an index in memory", inMemory [⟨a0, 0, 20, .read⟩]
    [lw a1 0 a0, andi a1 a1 3, slli a1 a1 2, add a1 a1 a0, lw a0 4 a1]
    [lbu a1 0 a0, andi a1 a1 3, addi a1 a1 1, slli a1 a1 2, add a1 a1 a0, lw a0 0 a1] [a1])]

private def refuted : List (String × Claim) := [
  ("the next element", { lookups 17 16 element [slli a5 a1 2, add a5 a5 a0, lw a0 4 a5] with }),
  ("a store and a load, with the wrong choice", buffer storeAndLoad (chosen 0)),
  ("a store that is missing", buffer storeAndLoad ((chosen 1).eraseIdx 7)),
  ("a byte with its sign and without it", lookups 16 16 [add a0 a0 a1, lb a0 0 a0] [add a0 a0 a1, lbu a0 0 a0] 1),
  ("another element for one index", lookups 8 8 element (addi a4 zero 5 :: bne a1 a4 8 :: addi a1 zero 4 :: element))]

/-- There is an input for which the address is not in the table, and the reason has these words. -/
private def refused : List (String × Claim × List String) := [
  ("an index that can be 16", lookups 16 17 element element', ["a1 = 0x00000010",
    "the left code gets to instruction 3, 0007a503, which loads from 0x", "names no part of memory"]),
  -- `slli t0, a1, 13; xor t0, t0, a1; lui t1, 0x12345; andi a1, a1, 15; bne t0, t1, 1f; li a1, 16; 1:`
  ("an index that is 16 for a rare input",
    let index := [0x00d59293#32, 0x00b2c2b3#32, 0x12345337#32, 0x00f5f593#32, bne t0 t1 8, addi a1 zero 16]
    { lookups 16 16 (index ++ element) (index ++ element) with assume := [fourAt a0] },
    ["a1 = 0x", "the left code gets to instruction 9, 0007a503, which loads from 0x"]),
  ("an index that can be 16 on the right side", lookups 16 17
    (addi a4 zero 16 :: bne a1 a4 8 :: addi a1 zero 0 :: element) element, ["a1 = 0x00000010",
    "the right code gets to instruction 3, 0007a503, which loads from 0x"])]

/-! ## Tables with given numbers -/

/-- Words from `a0` on that hold these numbers -/
private def given (numbers : List Nat) (left right : List Word) (access : Access := .read) : Claim :=
  { inMemory [⟨a0, 0, 4 * numbers.length, access⟩] left right [a1, a2, a3, a4, a5, t0, t1] with
    known := [⟨a0, 0, ClaimFile.wordBytes (numbers.map (BitVec.ofNat 32))⟩] }

/-- `table[a1 & mask]`, with words in the table -/
private def lookUp (mask : Nat) : List Word := [andi a1 a1 mask, slli a1 a1 2, add a0 a0 a1, lw a0 0 a0]

/-- The square of `a1 & 15` without a table: `x << i` is added for each bit `i` of `x` that is set -/
private def square : List Word :=
  [andi a1 a1 15, addi a0 zero 0] ++ (List.range 4).flatMap fun i =>
    [srli t0 a1 i, andi t0 t0 1, sub t0 zero t0, slli t1 a1 i, and' t0 t0 t1, add a0 a0 t0]

private def squares : List Nat := (List.range 16).map (· ^ 2)

/-- The squares with one wrong number, for the index 11 -/
private def wrongSquares : List Nat := squares.set 11 122

/-- The set bits of the byte in `a1`: one lookup for each half -/
private def bitsByTable : List Word :=
  [andi t0 a1 15, slli t0 t0 2, add t0 t0 a0, lw t0 0 t0, srli t1 a1 4, andi t1 t1 15, slli t1 t1 2, add t1 t1 a0,
    lw t1 0 t1, add a0 t0 t1]

/-- The same in a loop over the eight bits -/
private def bitsInLoop : List Word :=
  [andi a1 a1 255, addi a0 zero 0, addi a2 zero 8, andi t0 a1 1, add a0 a0 t0, srli a1 a1 1, addi a2 a2 (-1),
    bne a2 zero (-16)]

private def bitCounts : List Nat := (List.range 16).map fun n => (Nat.toDigits 2 n).count '1'

/-- What `bits` rounds of CRC-32 make of the numbers from 0 on. Each bit of the index changes the same bits. -/
private def crcTable (bits count : Nat) : List Nat := (List.range count).map fun i =>
  (List.range bits).foldl (fun n _ => n / 2 ^^^ (if n % 2 = 1 then 0xedb88320 else 0)) i

/-- The rounds, on the number in `a1`. The result is in `a0`. -/
private def crcRounds (bits : Nat) : List Word :=
  [lui a4 0xedb88000, addi a4 a4 0x320, addi a0 a1 0] ++ (List.replicate bits
    [andi a5 a0 1, sub a5 zero a5, and' a5 a5 a4, srli a0 a0 1, xor' a0 a0 a5]).flatten

/-- Four rounds: `table[a1 & 15] ^ a1 >> 4` -/
private def crcByTable : List Word := [srli a2 a1 4] ++ lookUp 15 ++ [xor' a0 a0 a2]

/-- `table[1] = a2`, then what is in `table[1]` -/
private def storeFixed : List Word := [sw a2 4 a0, lw a0 4 a0]

/-- `table[a1 & 3] = a2`, then what is in `table[a1 & 3]`, or with `other` in `table[1]` -/
private def storeChosen (other : Bool := false) : List Word :=
  [andi a1 a1 3, slli a1 a1 2, add a1 a1 a0, sw a2 0 a1] ++ if other then [lw a0 4 a0] else [lw a0 0 a1]

/-- The same store, and then `a0` is `a2`, or the number that the claim gives for `table[1]` -/
private def storeAndKeep (old : Bool) : List Word :=
  [andi a1 a1 3, slli a1 a1 2, add a1 a1 a0, sw a2 0 a1, addi a0 (if old then zero else a2) (if old then 20 else 0)]

private def givenProved : List (String × Claim) := [
  ("a store to an address that the code names replaces a given number",
    given [10, 20, 30, 40] storeFixed [sw a2 4 a0, addi a0 a2 0] .write),
  ("a store to an address that depends on the input replaces a given number",
    given [10, 20, 30, 40] (storeChosen) (storeAndKeep false) .write),
  ("the set bits of a byte, from two lookups and in a loop", given bitCounts bitsByTable bitsInLoop),
  ("the squares of 0 to 15", given squares (lookUp 15) square),
  ("four rounds of a CRC, and a lookup in a table of 16 words", given (crcTable 4 16) crcByTable (crcRounds 4)),
  -- a condition says that the index is in the table, and nothing in the code does
  ("the same for an index below 12, with a table of 12 words",
    let c := given (crcTable 4 12) element (crcRounds 4)
    { c with assume := .below a1 12 :: c.assume }),
  ("a store to a table for a CRC",
    given (crcTable 3 8) ([andi a1 a1 7, slli a1 a1 2, add a1 a1 a0, sw a2 0 a1, lw a0 0 a1])
      [andi a1 a1 7, slli a1 a1 2, add a1 a1 a0, addi a0 a2 0, sw a0 0 a1] .write),
  ("three times an index from a table of four words",
    given [0, 3, 6, 9] (lookUp 3) [andi a1 a1 3, slli a0 a1 1, add a0 a0 a1]),
  ("the second byte of a word, lowest byte first", given [0x05040302] [lbu a0 1 a0] [addi a0 zero 0x03]),
  ("the upper halfword of a word, lowest byte first", given [0x05040302] [lhu a0 2 a0] [addi a0 zero 0x504])]

/-- Pairs that are the same only if the claim said more than it does: the search finds a difference -/
private def givenTooLittle : List (String × Claim) := [
  ("a table without given numbers", { given squares (lookUp 15) square with known := [] }),
  ("a byte in the wrong order", given [0x05040302] [lbu a0 1 a0] [addi a0 zero 0x04]),
  ("a halfword in the wrong order", given [0x05040302] [lhu a0 2 a0] [addi a0 zero 0x405]),
  ("a word with only two given bytes",
    { given [0] [lw a0 0 a0] [addi a0 zero 0x302] with known := [⟨a0, 0, [0x02#8, 0x03#8]⟩] })]

/-- A difference, and the index in `a1` that the input has to have, as far as the code uses it -/
private def givenRefuted : List (String × Claim × Nat × Nat) := [
  ("a load behind a store does not see the old number",
    given [10, 20, 30, 40] storeFixed [sw a2 4 a0, addi a0 zero 20] .write, 0, 0),
  ("nor does a load behind a store to an address that depends on the input",
    given [10, 20, 30, 40] (storeChosen true) (storeAndKeep true) .write, 3, 1),
  ("four rounds of a CRC, with one wrong number", given ((crcTable 4 16).set 9 0x76dc4191) crcByTable (crcRounds 4),
    15, 9),
  ("a store to a table for a CRC, and a load of a number that it perhaps replaces",
    given (crcTable 3 8) [andi a1 a1 7, slli a1 a1 2, add a1 a1 a0, sw a2 0 a1, lw a0 20 a0]
      [andi a1 a1 7, slli a1 a1 2, add a1 a1 a0, lw a4 20 a0, sw a2 0 a1, addi a0 a4 0] .write, 7, 5),
  ("the squares with one wrong number", given wrongSquares (lookUp 15) square, 15, 11)]

def suite : Suite where
  name := "tables"
  run _ := do
    let search (c : Claim) : IO Equivalent.Outcome := IO.FS.withTempDir fun dir => do
      Equivalent.prove (← Workshop.setUp dir c) 120
    let describe : Equivalent.Outcome → String
      | .proved _ => "proved"
      | .different input => s!"different: {repr input}"
      | .refuted input cells => s!"refuted: {repr input}, {repr cells}"
      | .failed reason => s!"failed: {reason}"
    let group (cases : List (String × Claim)) (good : Claim → Equivalent.Outcome → Bool) : List (IO Result) :=
      cases.map fun (label, c) => do
        let outcome ← search c
        return check s!"{label}: {describe outcome}" (good c outcome)
    return .all [
      ← sideBySide <| areas.zipIdx.map fun (a, j) => IO.lazyPure fun _ => .all <| (List.range 100).map fun seed =>
        let (code, tables) := madeUp a (100 * j + seed)
        let found := (List.range 4).findSome? fun k => wrong a code tables (4 * seed + k)
        check s!"made-up code {seed} in area {j}: {found.getD ""}" found.isNone,
      .all <| withTables.map fun (word, t, cells, access, right) =>
        check s!"{word.toHex} is followed with {repr t} and {cells.map (·.text)}: {!right}" <|
          follows word t cells access == right,
      .all <| found.map fun (label, memory, code, tables) =>
        let found := (plans memory code).map (·.left.tables)
        check s!"tables for {label}: {repr found}" (found.toOption == some tables),
      .all <| notFound.map fun (label, memory, code, why) =>
        match plans memory code with
        | .ok found => check s!"{label}: {repr found}" false
        | .error reason => check s!"{label}: {reason}" (reason.endsWith why),
      ← sideBySide <|
        group (proved ++ givenProved) (fun _ outcome => outcome matches .proved _) ++
        group refuted (fun c outcome => match outcome with
          | .different input => differs c input
          | _ => false) ++
        group givenTooLittle (fun c outcome => match outcome with
          | .different input => differs c input
          | _ => false) ++
        group [("an index that can leave the table", given squares (lookUp 31) square),
            ("an index that can leave a table for a CRC", given (crcTable 4 16) (lookUp 31) (lookUp 31)),
            ("an index that can leave a table of ten words", given (crcTable 4 10) (lookUp 15) (lookUp 15))] (fun _ outcome =>
          match outcome with
          | .failed reason => reason.contains "names no part of memory"
          | _ => false) ++
        givenRefuted.flatMap (fun (label, c, mask, index) => group [(label, c)] fun c outcome => match outcome with
          | .different input => differs c input && (input.regs a1).toNat % (mask + 1) == index
          | _ => false) ++
        refused.flatMap fun (label, c, words) => group [(label, c)] fun _ outcome => match outcome with
          | .failed reason => words.all (reason.contains ·)
          | _ => false]

end Tests.Tables
