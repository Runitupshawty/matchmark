/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove
import Tests.Code
import Tests.Place
import Tests.Samples

/-!
# Cells of memory in the search for a proof

A cell is four bytes, or one, at an address that is a register's first value plus a constant. The checks compare what
the search says about cells with the addresses that they stand for. They run made-up code in the model and
through the clauses, and they search for proofs about code that loads and stores.
-/

set_option autoImplicit false

namespace Tests.Cells

open Matchmark Matchmark.Prove Matchmark.Prove.Sat RV32 Samples Place Code

/-! ## What is said about cells -/

def wordAt (reg : Reg) (offset : Word) : Cell := ⟨reg, offset, true⟩
def byteAt (reg : Reg) (offset : Word) : Cell := ⟨reg, offset, false⟩

/-- Around zero, and where a sum of two of them passes 2 ^ 32 -/
private def offsets : List Word := [-20, -8, -4, -3, -1, 0, 1, 2, 3, 4, 5, 8, 12, 0x7ffffffc, 0x80000000]

private def sizes : List Nat := [0, 1, 3, 4, 5, 8, 12, 2 ^ 32 - 4, 2 ^ 32 - 1, 2 ^ 32]

/--
A cell and a part of memory that count from the same place. What is said about them has to be true for the
addresses, and it has to be said whenever it is true. A load or store does not go from the last byte of a part
to its first one, even if the part is all of memory.
-/
private def onePlace (assume : List Cond) (reg partReg : Reg) (r : Regs) : Result :=
  .all <| offsets.flatMap fun offset => offsets.flatMap fun first => sizes.flatMap fun size =>
    [true, false].map fun word =>
      let cell := Cell.of assume reg offset word
      let part : Part := ⟨partReg, first, size, .write⟩
      let has (k n : Nat) : Bool := decide ((part.region r).Has (read r reg + offset + .ofNat 32 k) n)
      let inside := [1, 2, 4].map (cell.inside assume part)
      let outside := cell.outside assume part
      check s!"{repr cell} and {repr part}: inside {inside}, outside {outside}" <|
        cell.address r == read r reg + offset && inside == [1, 2, 4].map (has 0) &&
        outside == !(List.range cell.size).any (has · 1)

/-- The sizes of loads and stores for which these conditions say that the address of a cell is a multiple. -/
private def aligned : List (List Cond × Cell × List Nat) := [
  ([.multipleOf a0 4], wordAt a0 0, [1, 2, 4]), ([.multipleOf a0 4], wordAt a0 (-8), [1, 2, 4]),
  ([.multipleOf a0 16], byteAt a0 4, [1, 2, 4]), ([.multipleOf a1 4, .multipleOf a0 4], wordAt a0 4, [1, 2, 4]),
  ([], wordAt zero 0x40010000, [1, 2, 4]), ([], wordAt zero 0x40010002, [1, 2]), ([], byteAt zero 0x40010001, [1]),
  ([.multipleOf a0 4], wordAt a0 2, [1, 2]), ([.multipleOf a0 4], byteAt a0 1, [1]), ([], wordAt a0 0, [1]),
  ([.multipleOf a0 2], wordAt a0 0, [1, 2]), ([.multipleOf a0 6], byteAt a0 0, [1, 2]),
  ([.multipleOf a1 4], wordAt a0 0, [1]), ([.below a0 4], wordAt a0 0, [1])]

/-- Eight bytes that count, four that may only be read, and eight that may differ, one after the other. -/
private def threeParts : Claim :=
  { left := [], right := [], assume := [.multipleOf a0 4], mayDiffer := []
    memory := [⟨a0, 0, 8, .write⟩, ⟨a0, 8, 4, .read⟩, ⟨a0, 12, 8, .scratch⟩] }

/--
For these cells: how many bytes the code may load there at once, how many it may store, and whether all bytes of
the cell may differ
-/
private def uses : List (Claim × Cell × Nat × Nat × Bool) := [
  (threeParts, wordAt a0 0, 4, 4, false), (threeParts, wordAt a0 4, 4, 4, false),
  (threeParts, wordAt a0 8, 4, 0, false), (threeParts, wordAt a0 12, 4, 4, true),
  (threeParts, wordAt a0 16, 4, 4, true), (threeParts, wordAt a0 20, 0, 0, false),
  (threeParts, wordAt a0 (-4), 0, 0, false), (threeParts, wordAt a0 6, 2, 2, false),
  (threeParts, wordAt a0 10, 2, 0, false), (threeParts, byteAt a0 0, 4, 4, false),
  (threeParts, byteAt a0 3, 1, 1, false), (threeParts, byteAt a0 9, 1, 0, false),
  (threeParts, byteAt a0 12, 4, 4, true), (threeParts, byteAt a0 18, 2, 2, true),
  (threeParts, byteAt a0 19, 1, 1, true), (threeParts, byteAt a0 20, 0, 0, false),
  -- the address is a multiple of four, or of two, only by a condition
  ({ threeParts with assume := [] }, wordAt a0 0, 1, 1, false),
  ({ threeParts with assume := [.multipleOf a0 2] }, byteAt a0 12, 2, 2, true),
  -- no part has all four bytes, although each byte is in one
  ({ threeParts with memory := [⟨a0, 0, 2, .write⟩, ⟨a0, 2, 2, .write⟩] }, wordAt a0 0, 2, 2, false),
  ({ threeParts with memory := [⟨a0, 0, 1, .write⟩, ⟨a0, 1, 3, .write⟩] }, wordAt a0 0, 1, 1, false),
  -- two parts have the bytes, and one of them says what is allowed, or that they count
  ({ threeParts with memory := [⟨a0, 0, 8, .read⟩, ⟨a0, 0, 4, .write⟩] }, wordAt a0 0, 4, 4, false),
  ({ threeParts with memory := [⟨a0, 0, 8, .read⟩, ⟨a0, 0, 3, .write⟩] }, wordAt a0 0, 4, 2, false),
  ({ threeParts with memory := [⟨a0, 0, 8, .scratch⟩, ⟨a0, 3, 1, .read⟩] }, wordAt a0 0, 4, 4, false),
  ({ threeParts with memory := [⟨a0, 0, 8, .scratch⟩, ⟨a0, 3, 1, .read⟩] }, byteAt a0 2, 2, 2, true),
  ({ threeParts with memory := [⟨a0, 0, 8, .scratch⟩, ⟨a0, 3, 1, .read⟩] }, byteAt a0 3, 1, 1, false),
  ({ threeParts with memory := [⟨a0, 0, 8, .scratch⟩, ⟨a0, 4, 1, .write⟩] }, wordAt a0 0, 4, 4, true),
  -- a part at another register could be anywhere
  ({ threeParts with memory := [⟨a0, 0, 8, .scratch⟩, ⟨a1, 0, 4, .write⟩] }, wordAt a0 0, 4, 4, false),
  ({ threeParts with memory := [⟨a0, 0, 8, .scratch⟩, ⟨a1, 0, 0, .write⟩] }, wordAt a0 0, 4, 4, true),
  -- but not in a part that a condition keeps apart from it
  (besides ⟨a0, 0, 8, .scratch⟩ ⟨a1, 0, 4, .write⟩, wordAt a0 0, 4, 4, true),
  (besides ⟨a1, 0, 4, .write⟩ ⟨a0, 0, 8, .scratch⟩, wordAt a0 4, 4, 4, true),
  -- the condition is about another part, or about one that does not have the cell
  (besides ⟨a0, 0, 8, .scratch⟩ ⟨a1, 0, 2, .write⟩, wordAt a0 0, 4, 4, false),
  (besides ⟨a0, 4, 4, .scratch⟩ ⟨a1, 0, 4, .write⟩, wordAt a0 0, 4, 4, false),
  -- and says nothing about a third part, whichever of its two parts has the cell
  (besides ⟨a0, 0, 8, .scratch⟩ ⟨a1, 0, 4, .write⟩ [⟨a2, 0, 4, .write⟩], wordAt a0 0, 4, 4, false),
  (besides ⟨a1, 0, 4, .write⟩ ⟨a0, 0, 8, .scratch⟩ [⟨a2, 0, 4, .write⟩], wordAt a0 0, 4, 4, false)]
where
  /-- Eight bytes at `a0` that may differ, four at `a1` that count, `more`, and a condition about two parts -/
  besides (a b : Part) (more : List Part := []) : Claim :=
    { threeParts with
      memory := [⟨a0, 0, 8, .scratch⟩, ⟨a1, 0, 4, .write⟩] ++ more, assume := [.multipleOf a0 4, .apart a b] }

private def grids : List (List Cell × Bool) := [
  ([], true), ([wordAt a0 0], true), ([wordAt a0 0, wordAt a0 4, wordAt a0 (-4)], true),
  ([wordAt zero 0x1000, wordAt zero 0x1008], true), ([wordAt a0 0, wordAt a1 4], true),
  ([wordAt a0 0, wordAt a0 4, wordAt a1 0], true), ([wordAt a0 (-4), wordAt a1 0], true),
  ([wordAt a0 2, wordAt a0 6, wordAt a0 11], true),
  ([wordAt a0 0, byteAt a0 4, byteAt a0 5, wordAt a0 6], true), ([byteAt a0 (-1), byteAt a1 0], true),
  -- not in order, or twice the same
  ([wordAt a0 4, wordAt a0 0], false), ([wordAt a1 0, wordAt a0 4], false), ([byteAt a0 1, byteAt a0 0], false),
  ([wordAt a0 4, wordAt a0 4], false), ([byteAt a0 1, byteAt a0 1], false),
  -- one begins inside another
  ([wordAt a0 2, wordAt a0 4], false), ([wordAt a0 0, byteAt a0 3], false), ([wordAt a0 0, byteAt a0 4, wordAt a0 7,
    byteAt a0 10], false),
  -- one goes on at the first address behind the last one
  ([wordAt a0 (-3)], false), ([wordAt a0 (-3), wordAt a1 4], false)]

/-- Cells of `threeParts` and one behind them. They have different numbers, and their neighbours have none. -/
private def found : List Result :=
  let cells : List Cell := [wordAt a0 0, byteAt a0 4, byteAt a0 5, byteAt a0 6, byteAt a0 7, wordAt a0 8, wordAt a0 12,
    wordAt a0 20]
  let l := layout threeParts cells
  -- a store is allowed only if no other cell can have the same bytes
  let mixed := layout threeParts [wordAt a0 0, wordAt a1 0]
  let turned := layout threeParts [wordAt a0 4, wordAt a0 0]
  let within := layout threeParts [wordAt a0 0, byteAt a0 1]
  [check "the number of registers and cells" (l.width == 40),
    .all <| cells.zipIdx.map fun (cell, j) =>
      let slot := l.find cell.reg.toNat cell.offset
      check s!"cell {cell.text} is found" <| slot.any fun slot =>
        slot.cell == cell && slot.number == 32 + j && slot.load == cell.most threeParts false &&
          slot.store == cell.most threeParts true,
    -- some of these have the same key as `a0`
    .all <| [(a0, 16), (a0, -4), (a0, 1), (a0, 9), (a1, -4), (a1, 0), (9, 4), (zero, 40)].map
      fun ((reg, plus) : Reg × Word) =>
        check s!"no cell is at {(wordAt reg plus).text}" (l.find reg.toNat plus).isNone,
    -- an address can start from any row, and these two have the same keys as `a0` and `a0 + 5`
    check "no cell is at the number in row 266" (l.find 266 0).isNone,
    check "no cell is at the number in row 331" (l.find 331 0).isNone,
    .all <| [(mixed, "at one of two registers"), (turned, "in the wrong order"), (within, "with a byte in another")].map
      fun (l, label) => check s!"a cell {label}" <| (l.find 10 0).any fun slot => slot.load == 4 && slot.store == 0]

/-! ## Parts at more than one register -/

/-- Two words at each of three registers, and what the claim says about them -/
private def three (assume : List Cond) : Claim :=
  { left := [], right := [], assume := [fourAt a0, fourAt a1, fourAt a2] ++ assume, mayDiffer := []
    memory := [atA0, atA1, atA2] }

/-- Whether a proof follows a store to each of the cells. No other cell may have a byte in common with it. -/
private def stores (c : Claim) (cells : List Cell) : List Bool :=
  let l := layout c cells
  cells.map fun cell => (l.find cell.reg.toNat cell.offset).any (0 < ·.store)

private def allowed : List (Claim × List Cell × List Bool) := [
  (three [], [wordAt a0 0, wordAt a0 4], [true, true]),
  (three [], [byteAt a0 0, byteAt a0 1, wordAt a0 4], [true, true, true]),
  (three [], [wordAt a0 0, wordAt a1 0], [false, false]), (three [], [byteAt a0 0, byteAt a1 1], [false, false]),
  (three [.apart atA0 atA1], [wordAt a0 0, byteAt a0 4, wordAt a1 0, wordAt a1 4], [true, true, true, true]),
  -- nothing keeps the third part apart from the others, or only from the first one
  (three [.apart atA0 atA1], [wordAt a0 0, wordAt a1 0, wordAt a2 0], [false, false, false]),
  (three [.apart atA0 atA1, .apart atA2 atA0], [wordAt a0 0, wordAt a1 0, wordAt a2 0], [true, false, false]),
  -- the condition is about a smaller part, which does not have the second word, or only half of it
  (three [.apart ⟨a0, 0, 4, .write⟩ atA1], [wordAt a0 0, wordAt a0 4, wordAt a1 0], [true, false, false]),
  (three [.apart ⟨a0, 0, 6, .write⟩ atA1], [wordAt a0 4, wordAt a1 0], [false, false]),
  (three [.apart ⟨a0, 0, 6, .write⟩ atA1], [byteAt a0 4, byteAt a0 5, byteAt a0 6, wordAt a1 0],
    [true, true, false, false]),
  -- another condition says what the register holds
  (three [.apart atA0 atA1, .eq a0 0x1000], [wordAt zero 0x1000, wordAt a1 0], [true, true]),
  -- the cells are not in order
  (three [.apart atA0 atA1], [wordAt a1 0, wordAt a0 0], [false, false])]

/-- All ways to choose from a list -/
private def choices {α : Type} (list : List α) : List (List α) :=
  (List.range (2 ^ list.length)).map fun bits =>
    list.zipIdx.filterMap fun (value, i) => if bits.testBit i then some value else none

/-- Whether these cells have no byte in common, for one pair by itself -/
private def apart (assume : List Cond) (a b : Cell) : Bool :=
  a.reg == b.reg || assume.any fun
    | .apart p q => a.inside assume p a.size && b.inside assume q b.size ||
        a.inside assume q a.size && b.inside assume p b.size
    | _ => false

private def texts : List (Cell × String) :=
  [(wordAt a0 0, "a0"), (byteAt a0 4, "a0 + 4"), (wordAt sp (-8), "sp - 8"), (wordAt zero 0x40010000, "0x40010000")]

/-! ## Made-up code -/

/-- Memory with these numbers in these cells, and something else everywhere around them. -/
def memoryWith (r : Regs) (cells : List (Cell × Word)) : Mem :=
  cells.foldl (fun m (cell, v) => writeMem m (cell.address r) v cell.size) fun a => a.setWidth 8 ^^^ 0x5a#8

/-- Four words from `a0`. -/
private def fourWords : Claim :=
  { left := [], right := [], assume := [.multipleOf a0 4], mayDiffer := [], memory := [⟨a0, 0, 16, .write⟩] }

/-- The same as cells: the first and the last word, and each byte of the two words between them. -/
private def mixedCells : List Cell :=
  wordAt a0 0 :: ((List.range 8).map fun (k : Nat) => byteAt a0 (4 + .ofNat 32 k)) ++ [wordAt a0 12]

/--
Loads and stores of these four words, with sums and branches between them. With `small` some are of a halfword or
a byte in the two words in the middle. The addresses count from `a0`, or from `t0`, which moves along.
-/
private def madeUp (seed : Nat) (small : Bool) : List Encoded := Id.run do
  let mut g := mkStdGen seed
  let mut at' : Int := 0
  let mut code := [addi t0 a0 0]
  let reg (n : Nat) : Reg := [a1, a2, a3, a4, zero].getD n zero
  for _ in [0:14] do
    let (kind, g1) := randNat g 0 9
    let (x, g2) := randNat g1 0 4
    let (y, g3) := randNat g2 0 4
    let (word, g4) := randNat g3 0 7
    let (size, g5) := randNat g4 0 (if small then 5 else 0)
    let (byte, g6) := randNat g5 0 7
    g := g6
    let bytes := if size = 0 then 4 else if size < 3 then 2 else 1
    let to : Int := if bytes = 4 then 4 * (word % 4) else 4 + bytes * (byte / bytes)
    let (base, offset) := if word < 4 then (a0, to) else (t0, to - at')
    let (load, store) :=
      if bytes = 4 then (lw, sw)
      else if bytes = 2 then (if size = 1 then lh else lhu, sh)
      else (if size = 3 then lb else lbu, sb)
    let use := (if x < y then load else store) (reg x) offset base
    if kind < 5 then code := code ++ [use]
    else if kind < 7 then code := code ++ [branch (kind - 5) (reg x) (reg y) 8, use]
    else if kind = 7 then
      code := code ++ [addi t0 t0 (to - at')]
      at' := to
    else code := code ++ [add (reg x) (reg x) (reg y)]
  return code ++ [ret]

/--
What is wrong with the rows and clauses for this code, compared with a run in the model. The registers hold numbers
below `most`.
-/
private def wrong (cells : List Cell) (code : List Encoded) (seed most : Nat) : Option String := Id.run do
  let l := layout fourWords cells
  let bytes := byteRows 32 cells
  let some after := (Paths.start code (Sat.start l.width fourWords.assume bytes) (ownBytes bytes .empty)).bind
    (·.follow code (lines code) l none 100) | return some "gives up"
  let [p] := after.places | return some "not one place at the end"
  let number (i : Nat) : Nat := (seed + i) * 2654435761 % 2 ^ 32
  let start : List Word := (List.range 32).map fun i =>
    if i = 0 then 0#32 else if i = 10 then .ofNat 32 (4 * number i) else .ofNat 32 (number i % most)
  let words : List Word := cells.zipIdx.map fun (cell, j) =>
    .ofNat 32 (if cell.word then number (32 + j) else number (32 + j) / 2 ^ 24)
  let r : Regs := fun i => start.getD i.toNat 0#32
  let all ← match numbers after (start ++ words).toArray ((List.range l.width).map p.row) with
    | .ok all => pure all
    | .error e => return some e
  let rows (q : Nat) : Word := all.getD q 0#32
  if !p.guard.eval rows then return some "the place at the end has a guard that is zero"
  let mem := memoryWith r (cells.zip words)
  let some e := runInModel code (fourWords.parts r) 100 0 ⟨r, mem⟩ | return some "the model does not return"
  for i in [0:32] do
    if rows (p.row i) != read e.regs (.ofNat 5 i) then return some s!"register {i} has another number"
  for (cell, j) in cells.zipIdx do
    if rows (p.row (32 + j)) != readMem e.mem (cell.address r) cell.size then
      return some s!"{cell.text} has another number"
  return none

/-- Each load and each store that is possible in the two words in the middle -/
private def everyUse : List Word :=
  let uses : List (Nat × (Reg → Int → Reg → Word)) :=
    [(1, lb), (1, lbu), (1, sb), (2, lh), (2, lhu), (2, sh), (4, lw), (4, sw)]
  uses.flatMap fun (size, use) => (List.range (8 / size)).map fun (k : Nat) => use a1 (4 + size * k) a0

/-! ## The search -/

/-- Whether a proof can follow this load or store, if it names these cells. -/
private def followsWith (word : Word) (cells : List Cell) : Bool :=
  (Sat.problem (inMemory (pair .write) [word] [word]) cells { steps := [2] } { steps := [2] }).isSome

/-- Whether a proof can follow this load or store, if it names the cell of four bytes at `a0` plus `offset`. -/
private def follows (word : Word) (offset : Int := 0) : Bool := followsWith word [wordAt a0 (.ofInt 32 offset)]

/-- A load or store, the bytes behind `a0` that are cells of their own, and whether a proof can follow it with them -/
private def withBytes : List (Word × List Word × Bool) := [
  (lbu a1 0 a0, [0], true), (lbu a1 0 a0, [1], false), (lb a1 7 a0, [7], true), (sb a1 3 a0, [3], true),
  (lb a1 8 a0, [8], false), (sb a1 (-1) a0, [-1], false),
  (lh a1 2 a0, [2, 3], true), (lhu a1 2 a0, [2], false), (lhu a1 2 a0, [3], false), (sh a1 6 a0, [6, 7], true),
  (sh a1 6 a0, [6], false), (lh a1 1 a0, [1, 2], false), (sh a1 1 a0, [1, 2], false),
  (lw a1 0 a0, [0, 1, 2, 3], true), (lw a1 0 a0, [0, 1, 2], false), (lw a1 0 a0, [0, 1, 3], false),
  (lw a1 0 a0, [1, 2, 3], false), (lw a1 1 a0, [1, 2, 3, 4], false), (sw a1 4 a0, [4, 5, 6, 7], true),
  (sw a1 4 a0, [4, 6, 7], false), (sw a1 6 a0, [6, 7, 8, 9], false)]

/-- Two parts of 16 bytes, one to read at `a1` and one to write at `a0` -/
private def copy16 (left right : List Word) : Claim :=
  let from' : Part := ⟨a1, 0, 16, .read⟩
  let to : Part := ⟨a0, 0, 16, .write⟩
  inMemory [from', to] left right [t0] [fourAt a0, fourAt a1, .apart from' to]

/-- Puts four bytes from `a0` on together in `t0`. The numbers are the places at which they get there. -/
private def together (places : List Nat) : List Word :=
  addi t0 zero 0 :: places.zipIdx.flatMap fun (place, k) => [lbu t1 k a0, slli t1 t1 (8 * place), or' t0 t0 t1]

/-- Stores these bytes of `a1` one behind the other from `a0` on. -/
private def apartFrom (places : List Nat) : List Word :=
  places.zipIdx.flatMap fun (place, k) => [srli t0 a1 (8 * place), sb t0 k a0]

/-- `a0 + a1 + a2`, once with two registers that the code saves in a stack frame and takes back -/
private def frame (access : Access) : Claim := inMemory (stack access)
  [addi sp sp (-16), sw s0 8 sp, sw s1 4 sp, add s0 a0 a1, add s1 s0 a2, addi a0 s1 0, lw s0 8 sp, lw s1 4 sp,
    addi sp sp 16]
  [add a0 a0 a1, add a0 a0 a2] [] [.multipleOf sp 16]

/-- One number in ten words, stored from the first to the last and from the last to the first. -/
private def filled : Claim := inMemory [⟨a0, 0, 40, .write⟩] fill
  [addi a5 a0 40, addi a5 a5 (-4), sw a1 0 a5, bne a5 a0 (-8)] [a0, a5]

/-- Both sides come to the same rows, so nothing is left for the solver. -/
private def settled : List (String × Claim) := [
  ("two stores in the other order", inMemory (pair .write) [sw a1 0 a0, sw a2 4 a0] [sw a2 4 a0, sw a1 0 a0]),
  ("a stack frame", frame .scratch),
  ("ten words added up with an index", tenWords [addi a5 zero 10, addi a4 zero 0, addi a2 zero 0, slli a3 a2 2,
    add a3 a0 a3, lw a3 0 a3, addi a2 a2 1, add a4 a4 a3, bne a2 a5 (-20), addi a0 a4 0]),
  ("ten words added up from the last one", tenWords
    [addi a5 a0 40, addi a4 zero 0, lw a3 (-4) a5, addi a5 a5 (-4), add a4 a3 a4, bne a5 a0 (-12), addi a0 a4 0]),
  ("ten words filled from both ends", filled),
  ("two loads in the other order", inMemory (pair .read) [lw a1 0 a0, lw a2 4 a0] [lw a2 4 a0, lw a1 0 a0]),
  -- the two words may be at the same place
  ("loads at two registers", inMemory [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩] [lw a2 0 a0, lw a3 0 a1]
    [lw a3 0 a1, lw a2 0 a0] [] [fourAt a0, fourAt a1]),
  ("stores to two parts in the other order", twoParts [sw a2 0 a0, sw a3 0 a1] [sw a3 0 a1, sw a2 0 a0]),
  ("two words copied one after the other, and both at once",
    twoParts [lw a2 0 a1, sw a2 0 a0, lw a2 4 a1, sw a2 4 a0]
      [lw a2 0 a1, lw a3 4 a1, sw a2 0 a0, sw a3 4 a0] [a2, a3]),
  ("a stack frame beside a word that counts", inMemory [atA0, ⟨sp, -16, 16, .scratch⟩]
    [sw s0 (-4) sp, lw s0 0 a0, addi s0 s0 1, sw s0 0 a0, lw s0 (-4) sp] [lw t0 0 a0, addi t0 t0 1, sw t0 0 a0] [t0]
    [fourAt a0, fourAt sp, .apart atA0 ⟨sp, -16, 16, .scratch⟩]),
  ("a number that is stored and loaded again", inMemory (pair .write) [sw a1 0 a0, lw a2 0 a0]
    [sw a1 0 a0, addi a2 a1 0]),
  ("a store that the next one replaces", inMemory (pair .write) [sw a1 0 a0, sw a2 0 a0] [sw a2 0 a0]),
  ("a store of what is there", inMemory (pair .write) [lw t0 0 a0, sw t0 0 a0] [] [t0]),
  ("a load whose number may differ", inMemory (pair .read) [lw t0 0 a0] [] [t0]),
  ("other numbers in memory that may differ", inMemory (stack .scratch) [sw a1 (-4) sp] [sw a2 (-4) sp] []
    [.multipleOf sp 16]),
  ("a load to `x0`, and a store of zero", inMemory (pair .write) [lw zero 4 a0, sw zero 0 a0]
    [addi a5 zero 0, sw a5 0 a0] [a5]),
  -- `lui a5, 0x40010`
  ("a fixed address, and a register that holds it", inMemory (pair .write) [0x400107b7#32, sw a1 4 a5] [sw a1 4 a0]
    [a5] [.eq a0 0x40010000]),
  ("addresses below a register's value", inMemory [⟨a0, -8, 8, .write⟩] [sw a1 (-8) a0, sw a2 (-4) a0]
    [addi a5 a0 (-8), sw a2 4 a5, sw a1 0 a5] [a5]),
  ("a part to read and one to write", inMemory [⟨a0, 0, 4, .read⟩, ⟨a0, 4, 4, .write⟩]
    [lw t0 0 a0, sw t0 4 a0, addi a1 t0 0] [lw a1 0 a0, sw a1 4 a0] [t0]),
  ("a store on one of two ways", inMemory (pair .write) [beq a1 zero 8, sw a2 0 a0]
    [lw t0 0 a0, beq a1 zero 8, addi t0 a2 0, sw t0 0 a0] [t0]),
  -- `j .+8` between the two stores on the left
  ("a store on each of two ways", inMemory (pair .write) [beq a1 zero 12, sw a2 0 a0, 0x0080006f#32, sw a3 0 a0]
    [addi t0 a3 0, beq a1 zero 8, addi t0 a2 0, sw t0 0 a0] [t0]),
  ("the sum of four bytes at their places, and the word", inMemory (pair .read)
    [lbu t0 0 a0, lbu t1 1 a0, slli t1 t1 8, add t0 t0 t1, lbu t1 2 a0, slli t1 t1 16, add t0 t0 t1, lbu t1 3 a0,
      slli t1 t1 24, add t0 t0 t1] [lw t0 0 a0] [t1]),
  ("a byte with its sign", inMemory (pair .read) [lb a1 0 a0] [lbu a1 0 a0, slli a1 a1 24, srai a1 a1 24]),
  ("a halfword with its sign", inMemory (pair .read) [lh a1 2 a0] [lhu a1 2 a0, slli a1 a1 16, srai a1 a1 16]),
  ("16 bytes copied one by one, and word by word", copy16
    [addi a5 a1 16, lbu t0 0 a1, sb t0 0 a0, addi a1 a1 1, addi a0 a0 1, bne a1 a5 (-16)]
    [addi a5 a1 16, lw t0 0 a1, sw t0 0 a0, addi a1 a1 4, addi a0 a0 4, bne a1 a5 (-16)]),
  ("eight bytes set to zero, and two words", inMemory (pair .write)
    [addi a5 a0 8, sb zero 0 a0, addi a0 a0 1, bne a0 a5 (-8)] [sw zero 0 a0, sw zero 4 a0, addi a0 a0 8] [a5]),
  ("a number that is stored as bytes and loaded again", inMemory (pair .write) [sw a1 0 a0, lbu a2 1 a0, lw a3 0 a0]
    [sw a1 0 a0, lbu a2 1 a0, addi a3 a1 0]),
  ("an address that is stored as bytes, loaded again and used", inMemory [⟨a0, 0, 8, .write⟩, ⟨a1, 0, 8, .read⟩]
    [sw a1 0 a0, lbu a2 0 a0, lw a3 0 a0, lw a4 4 a3] [sw a1 0 a0, lbu a2 0 a0, addi a3 a1 0, lw a4 4 a1] []
    [fourAt a0, fourAt a1, .apart ⟨a0, 0, 8, .write⟩ ⟨a1, 0, 8, .read⟩]),
  ("a byte that is copied and compared", inMemory (pair .write)
    [lbu t0 0 a0, sb t0 1 a0, lbu t1 1 a0, beq t0 t1 8, sb zero 2 a0] [lbu t0 0 a0, sb t0 1 a0] [t1]),
  ("two bytes that change places, at any address", inMemory (pair .write)
    [lbu t0 0 a0, lbu t1 1 a0, sb t1 0 a0, sb t0 1 a0] [lbu t1 1 a0, lbu t0 0 a0, sb t0 1 a0, sb t1 0 a0] [] [])]

/-- The solver has to show that both sides end with the same numbers. -/
private def proved : List (String × Claim) := [
  -- `srai t0, a1, 31; not t0, t0; lw t1, 0(a0); and t1, t1, t0; sw t1, 0(a0)` on the right
  ("a store on one of two ways, and no branch", inMemory (pair .write) [bge a1 zero 8, sw zero 0 a0]
    [0x41f5d293#32, 0xfff2c293#32, lw t1 0 a0, 0x00537333#32, sw t1 0 a0] [t0, t1]),
  -- `or a3, a1, a2` against `xor a3, a1, a2; and a4, a1, a2; add a3, a3, a4`
  ("the same number is stored, but calculated in another way", inMemory (pair .write)
    [lw a1 0 a0, 0x00c5e6b3#32, sw a3 4 a0]
    [lw a1 0 a0, 0x00c5c6b3#32, 0x00c5f733#32, add a3 a3 a4, sw a3 4 a0] [a4]),
  ("four bytes put together, and the word", inMemory (pair .read) (together [0, 1, 2, 3]) [lw t0 0 a0] [t1]),
  ("a word stored byte by byte", inMemory (pair .write) (apartFrom [0, 1, 2, 3]) [sw a1 0 a0] [t0]),
  -- a cell for this load would have two bytes in common with the first word, and then no store would be possible
  ("a load between two words, where no run gets to", inMemory (pair .write)
    [andi t0 a2 1, addi t0 t0 1, addi t1 zero 3, bne t0 t1 8, lw a3 2 a0, sw a1 0 a0] [sw a1 0 a0] [t0, t1]),
  ("the lowest byte of a word", inMemory (pair .read) [lw a1 0 a0, andi a1 a1 255] [lbu a1 0 a0]),
  ("two halfwords stored in a word, and all of it", inMemory (pair .write) [sh a1 0 a0, srli t0 a1 16, sh t0 2 a0]
    [sw a1 0 a0] [t0])]

/-- Claims that do not hold, and the solver has to name registers and memory that show it. -/
private def refuted : List (String × Claim) := [
  ("another number is stored", inMemory (pair .write) [sw a1 0 a0, sw a2 4 a0] [sw a2 4 a0, sw a2 0 a0]),
  ("a stack frame that counts", frame .write),
  ("a store is missing", inMemory (pair .write) [sw a1 0 a0, sw a2 4 a0] [sw a1 0 a0]),
  ("two stores to one address in the other order", inMemory (pair .write) [sw a1 0 a0, sw a2 0 a0]
    [sw a2 0 a0, sw a1 0 a0]),
  ("a load before a store and behind it", inMemory (pair .write) [lw a2 0 a0, sw a1 0 a0] [sw a1 0 a0, lw a2 0 a0]),
  ("a copy from the wrong part", twoParts [lw a2 0 a1, sw a2 0 a0] [lw a2 0 a0, sw a2 0 a1] [a2]),
  ("a load from the next word", inMemory (pair .read) [lw a1 0 a0] [lw a1 4 a0]),
  -- `xor t0, t0, t1; sltiu a0, t0, 1`: 1 if the word is 0x12345678
  ("one word of all is another case", inMemory (pair .read)
    [lw t0 0 a0, lui t1 0x12345000, addi t1 t1 0x678, 0x0062c2b3#32, 0x0012b513#32] [addi a0 zero 0] [t0, t1]),
  -- `sub a0, t0, t1`: 0 as long as both registers have the same address
  ("a difference between two words", inMemory [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩]
    [lw t0 0 a0, lw t1 0 a1, 0x40628533#32] [addi a0 zero 0] [t0, t1] [fourAt a0, fourAt a1]),
  ("the first of ten words twice and the last one not at all", tenWords
    [addi a5 a0 36, lw a4 0 a0, lw a3 0 a0, addi a0 a0 4, add a4 a4 a3, bne a0 a5 (-12), addi a0 a4 0]),
  ("one word too few", inMemory [⟨a0, 0, 40, .write⟩] fill
    [addi a5 a0 40, addi a5 a5 (-4), sw a1 0 a5, addi t0 a0 4, bne a5 t0 (-12)] [t0, a0, a5]),
  ("four bytes put together in another order", inMemory (pair .read) (together [0, 2, 1, 3]) [lw t0 0 a0] [t1]),
  ("a word stored byte by byte in another order", inMemory (pair .write) (apartFrom [0, 1, 3, 2]) [sw a1 0 a0] [t0]),
  ("a byte with its sign and without it", inMemory (pair .read) [lb a1 0 a0] [lbu a1 0 a0]),
  ("a halfword with its sign and without it", inMemory (pair .read) [lh a1 0 a0] [lhu a1 0 a0]),
  ("a store of a byte, and one of a halfword", inMemory (pair .write) [sb a1 0 a0] [sh a1 0 a0]),
  -- 1 if the four bytes are 78 56 34 12
  ("four bytes of all are another case", inMemory (pair .read)
    [addi a2 zero 0, lbu t0 0 a0, addi t1 zero 0x78, bne t0 t1 44, lbu t0 1 a0, addi t1 zero 0x56, bne t0 t1 32,
      lbu t0 2 a0, addi t1 zero 0x34, bne t0 t1 20, lbu t0 3 a0, addi t1 zero 0x12, bne t0 t1 8, addi a2 zero 1]
    [addi a2 zero 0] [t0, t1]),
  ("four bytes that count among those that may differ",
    inMemory [⟨sp, -16, 16, .scratch⟩, ⟨sp, -8, 4, .write⟩] [sw a1 (-8) sp] [sw a2 (-8) sp] [] [.multipleOf sp 16])]

/-- Why there is no proof, with the side, the number and the word of the instruction that it is about -/
private def refused : List (String × Claim × String × Nat × Word × String) :=
  let one (code : List Word) := inMemory (pair .write) code code
  let none' := ", and the claim names no part of memory that has all of them"
  let four := ", and no condition says that this is a multiple of 4"
  let same (other : String) := s!". Another load or store uses the four bytes at {other}, and no condition keeps " ++
    "the two apart, so Matchmark cannot say what the store changes"
  let elsewhere (address : String) := s!"loads from {address}, and the claim names no part of memory that has all of " ++
    "these bytes"
  [("no condition on the register", inMemory (pair .write) [sw a1 0 a0] [sw a1 0 a0] [] [], "left", 1, sw a1 0 a0,
      "stores to the four bytes at a0" ++ four),
    ("a condition on another register", inMemory (pair .write) [lw a1 0 a0] [lw a1 0 a0] [] [fourAt a1], "left", 1,
      lw a1 0 a0, "loads from the four bytes at a0" ++ four),
    ("an address between two words", one [sw a1 2 a0], "left", 1, sw a1 2 a0,
      "stores to the four bytes at a0 + 2" ++ four),
    ("an address behind the part", one [sw a1 0 a0, sw a2 8 a0], "left", 2, sw a2 8 a0,
      "stores to the four bytes at a0 + 8" ++ none'),
    ("an address before the part", one [lw a1 (-4) a0], "left", 1, lw a1 (-4) a0,
      "loads from the four bytes at a0 - 4" ++ none'),
    ("a part that ends inside the word", inMemory [⟨a0, 0, 6, .write⟩] [sw a1 0 a0] [sw a1 0 a0, lw a2 4 a0],
      "right", 2, lw a2 4 a0, "loads from the four bytes at a0 + 4" ++ none'),
    ("a store to a part to read", inMemory (pair .read) [lw a1 0 a0] [lw a1 0 a0, sw a1 0 a0], "right", 2, sw a1 0 a0,
      "stores to the four bytes at a0, which the claim only lets the code read"),
    ("stores at two registers", inMemory [⟨a0, 0, 4, .write⟩, ⟨a1, 0, 4, .write⟩] [sw a2 0 a0, sw a3 0 a1]
      [sw a3 0 a1, sw a2 0 a0] [] [fourAt a0, fourAt a1], "left", 1, sw a2 0 a0,
      "stores to the four bytes at a0" ++ same "a1"),
    ("a store that may reach a third part", inMemory [atA0, atA1, atA2] [lw a3 0 a1, sw a3 0 a0] [lw a3 0 a2] []
      [fourAt a0, fourAt a1, fourAt a2, .apart atA0 atA1, .apart atA1 atA2], "left", 2, sw a3 0 a0,
      "stores to the four bytes at a0" ++ same "a2"),
    ("a store beside a fixed address", inMemory [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .write⟩] [lw a2 0 a0, sw a2 0 a1]
      [lw a2 0 a0, sw a2 0 a1] [] [.eq a0 0x40010000, fourAt a1], "left", 2, sw a2 0 a1,
      "stores to the four bytes at a1" ++ same "0x40010000"),
    ("a sum of two registers as an address", one [add a5 a0 a1, lw a2 0 a5], "left", 2, lw a2 0 a5,
      elsewhere "0x00000008"),
    ("an address from memory", one [lw a5 0 a0, lw a2 0 a5], "left", 2, lw a2 0 a5,
      elsewhere "0x00000000"),
    ("an address that is known on one of two ways", one [beq a1 zero 8, add a0 a0 a1, lw a2 0 a0], "left", 3,
      lw a2 0 a0, elsewhere "0x00000008"),
    ("no memory", inMemory [] [lw a2 0 a0] [lw a2 0 a0], "left", 1, lw a2 0 a0,
      "uses memory, and the claim names none"),
    ("a byte behind the part", one [lbu a1 8 a0], "left", 1, lbu a1 8 a0,
      "loads from the byte at a0 + 8, and the claim names no part of memory that has it"),
    ("a halfword at the end of a part", inMemory [⟨a0, 0, 7, .write⟩] [sh a1 6 a0] [], "left", 1, sh a1 6 a0,
      "stores to the two bytes at a0 + 6" ++ none'),
    ("a halfword between two others", one [lhu a1 1 a0], "left", 1, lhu a1 1 a0,
      "loads from the two bytes at a0 + 1, and no condition says that this is a multiple of 2"),
    ("a word at bytes that are used alone", inMemory (pair .write) [sb a1 0 a0, lw a2 0 a0] [] [] [.multipleOf a0 2],
      "left", 2, lw a2 0 a0, "loads from the four bytes at a0" ++ four),
    ("bytes at two registers", inMemory [⟨a0, 0, 4, .write⟩, ⟨a1, 0, 4, .write⟩] [lbu a2 3 a1, sb a2 0 a0]
      [lbu a2 3 a1, sb a2 0 a0] [] [], "left", 2, sb a2 0 a0, "stores to the byte at a0. Another load or store uses " ++
        "the byte at a1 + 3, and no condition keeps the two apart, so Matchmark cannot say what the store changes")]

/-- Memory with a cell at `a0`, and the part whose bytes it may have although only that part has to be the same -/
private def notes : List (String × List Part × List Cond × Option Part) :=
  let scratch (reg : Reg) : Part := ⟨reg, 0, 4, .scratch⟩
  let counts (reg : Reg) : Part := ⟨reg, 0, 4, .write⟩
  [("a part that may be at another one", [scratch a0, counts a1], [], some (counts a1)),
    ("two parts that are apart", [scratch a0, counts a1], [.apart (scratch a0) (counts a1)], none),
    ("two parts that count", [counts a0, counts a1], [], none),
    ("two parts that may differ", [scratch a0, scratch a1], [], none),
    ("two parts at one register", [scratch a0, counts a0], [], none)]

/-- The cells for a claim, in their order. -/
private def cellsOf : List (String × Claim × List Cell) := [
  ("ten words", tenWords [], (List.range 10).map fun i => wordAt a0 (.ofNat 32 (4 * i))),
  ("ten words from both ends", filled, (List.range 10).map fun i => wordAt a0 (.ofNat 32 (4 * i))),
  ("a stack frame", frame .scratch, [wordAt sp (-12), wordAt sp (-8)]),
  ("both sides of a register's value", inMemory [⟨a0, -8, 16, .write⟩] [sw a1 (-8) a0] [sw a1 4 a0],
    [wordAt a0 4, wordAt a0 (-8)]),
  ("two registers", inMemory [⟨a1, 0, 4, .read⟩, ⟨a0, 0, 4, .read⟩] [lw a2 0 a1] [lw a2 0 a0] [] [fourAt a0, fourAt a1],
    [wordAt a0 0, wordAt a1 0]),
  ("a register that a condition fixes", inMemory (pair .write) [sw a1 4 a0] [] [] [.eq a0 0x40010000],
    [wordAt zero 0x40010004]),
  ("no memory", swapped, []),
  ("two bytes", inMemory (pair .read) [lbu a1 5 a0, lb a1 2 a0] [], [byteAt a0 2, byteAt a0 5]),
  ("a halfword", inMemory (pair .read) [lhu a1 2 a0] [], [byteAt a0 2, byteAt a0 3]),
  ("a word and one of its bytes", inMemory (pair .read) [lw a1 0 a0, lw a2 4 a0, lbu a3 6 a0] [],
    wordAt a0 0 :: (List.range 4).map fun (k : Nat) => byteAt a0 (4 + .ofNat 32 k)),
  ("a word at one register and a byte at another", inMemory [⟨a0, 0, 4, .read⟩, ⟨a1, 0, 4, .read⟩]
    [lw a2 0 a0, lbu a3 0 a1] [], [wordAt a0 0, byteAt a1 0]),
  ("a word, one of its bytes and a byte of another word",
    inMemory (pair .read) [lw a1 4 a0, lbu a2 6 a0, lbu a3 1 a0] [],
    byteAt a0 1 :: (List.range 4).map fun (k : Nat) => byteAt a0 (4 + .ofNat 32 k)),
  ("bytes on one side and words on the other", copy16
    [addi a5 a1 16, lw t0 0 a1, sw t0 0 a0, addi a1 a1 4, addi a0 a0 4, bne a1 a5 (-16)]
    [lbu t0 0 a1, sb t0 0 a0, lbu t0 9 a1],
    [byteAt a0 0, byteAt a0 1, byteAt a0 2, byteAt a0 3, wordAt a0 4, wordAt a0 8, wordAt a0 12] ++
    [byteAt a1 0, byteAt a1 1, byteAt a1 2, byteAt a1 3, wordAt a1 4] ++
    [byteAt a1 8, byteAt a1 9, byteAt a1 10, byteAt a1 11, wordAt a1 12])]

/-- Stores a byte, loads it again, and starts from the beginning if it is another one. -/
private def copyOnce : List Word := [lbu t0 0 a0, sb t0 1 a0, lbu t1 1 a0, bne t0 t1 (-12)]

/-- What comes before that, and how many steps all of it takes. The two bytes in the second case may be the same one. -/
private def beforeCopy : List (List Word × Nat) := [([], 5), ([lbu a2 0 a2, lbu a3 0 a3], 7)]

/-- Code that loads from the address in a word, if that is not zero. No proof follows that load to other memory. -/
private def loadsThere : Claim :=
  let code := [lw a1 0 a0, beq a1 zero 8, lw a1 0 a1]
  inMemory (pair .read) code code

/-- What is wrong with a plan for the code above, if these are the first bytes at 0x1000 -/
private def withAddress (bytes : List (BitVec 8)) : Option String :=
  let bytes := bytes.zipIdx.map fun (byte, k) => (0x1000#32 + .ofNat 32 k, byte)
  match Sat.plans loadsThere [{ registers := [(a0, 0x1000#32)], bytes }] with
  | .error reason => reason
  | .ok _ => none

/-- The first question for the solver: whether both sides can end in different ways. -/
private def question (c : Claim) : Option Sat.Problem := do
  let input ← (Input.meeting c.assume).toOption
  let plans ← (Sat.plans c [input]).toOption
  Sat.problem c plans.cells plans.left plans.right

def suite : Suite where
  name := "cells of memory"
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
      .all <| named.map fun (word, instr) =>
        check s!"{word.toHex} is {repr (decode word)}" (decode word == some instr),
      onePlace [] a0 a0 fun _ => 0x1004,
      onePlace [] a0 a0 fun _ => 0xfffffffe,
      onePlace [.eq a0 0x1000, .eq a1 0x0ff8] a0 a1 fun i => if i = a0 then 0x1000 else if i = a1 then 0x0ff8 else 0,
      check "nothing is known about parts at another register" <| offsets.all fun offset =>
        let cell := Cell.of [] a0 offset true
        !cell.inside [] ⟨a1, 0, 2 ^ 32, .write⟩ 1 && !cell.outside [] ⟨a1, 0, 1, .write⟩,
      .all <| aligned.map fun (assume, cell, right) =>
        let found := [1, 2, 4].filter (cell.aligned assume)
        check s!"{cell.text} is a multiple of {found} with {repr assume}" (found == right),
      .all <| uses.map fun (c, cell, load, store, scratch) =>
        let found := (cell.most c false, cell.most c true, cell.scratch c)
        check s!"{repr cell} in {repr c.memory}: {found}" (found == (load, store, scratch)),
      .all <| notes.map fun (label, memory, assume, right) =>
        let claim := inMemory memory [] [] [] (fourAt a0 :: assume)
        check s!"the note about {label}" (unclear claim [wordAt a0 0] == right.map (wordAt a0 0, ·)),
      .all <| grids.map fun (cells, right) => check s!"{repr cells} is a grid: {!right}" (grid 0 cells == right),
      .all found,
      .all <| allowed.map fun (c, cells, right) =>
        check s!"stores to {repr cells} with {repr c.assume}: {stores c cells}" (stores c cells == right),
      .all <| (choices [.apart atA0 atA1, .apart atA1 atA0, .apart atA1 atA2, .apart atA2 atA0,
          .apart ⟨a0, 0, 4, .write⟩ atA2]).flatMap fun assume =>
        (choices [wordAt a0 0, byteAt a0 4, byteAt a0 5, wordAt a1 0, byteAt a1 7, wordAt a2 0]).map fun cells =>
          check s!"stores to {cells.map (·.text)} with {repr assume}" <|
            stores (three assume) cells == cells.map fun cell => cells.all fun other =>
              other == cell || apart assume cell other,
      -- the search only names cells that the claim allows, but a proof can name others
      check "a load from the second word of a part is not followed" (follows (lw a1 4 a0) 4),
      check "a load from the word behind a part is followed" !follows (lw a1 8 a0) 8,
      check "a store to the second word of a part is not followed" (follows (sw a1 4 a0) 4),
      check "a store to the word behind a part is followed" !follows (sw a1 8 a0) 8,
      check "a load of a byte is followed in a cell of four bytes" !follows (lbu a1 0 a0),
      check "a store of a halfword is followed in a cell of four bytes" !follows (sh a1 0 a0),
      .all <| withBytes.map fun (word, bytes, right) =>
        check s!"{word.toHex} is followed with cells for {bytes}: {!right}" <|
          followsWith word (bytes.map (byteAt a0)) == right,
      .all <| texts.map fun (cell, text) => check s!"{cell.text} is {text}" (cell.text == text),
      .all <| (List.range 400).map fun seed =>
        let found := wrong [wordAt a0 0, wordAt a0 4, wordAt a0 8, wordAt a0 12] (madeUp seed false) seed 3
        check s!"made-up code {seed}: {found.getD ""}" found.isNone,
      .all <| (List.range 400).map fun seed =>
        let found := wrong mixedCells (madeUp seed true) seed 3
        check s!"made-up code {seed} with single bytes: {found.getD ""}" found.isNone,
      .all <| everyUse.flatMap fun word => (List.range 8).map fun seed =>
        let found := wrong mixedCells [word, ret] seed (2 ^ 32)
        check s!"{word.toHex} among bytes, with numbers {seed}: {found.getD ""}" found.isNone,
      .all <| cellsOf.map fun (label, c, right) =>
        let found := ((Input.meeting c.assume).mapError (·.text)).bind fun input => Sat.plans c [input]
        check s!"cells for {label}: {repr found}" ((found.toOption.map (·.cells)) == some right),
      .all <| beforeCopy.map fun (before, steps) =>
        let others : List Part := [⟨a2, 0, 1, .read⟩, ⟨a3, 0, 1, .read⟩]
        let found := Sat.plans (inMemory (⟨a0, 0, 2, .write⟩ :: others) (before ++ copyOnce) (before ++ copyOnce) []
          (others.map (.apart ⟨a0, 0, 2, .write⟩ ·))) [{ registers := [(a0, 0x1000), (a2, 0x2000), (a3, 0x2000)] }]
        check s!"a byte that is loaded after a store, behind {before.length} loads: {repr found}" <|
          found.toOption.map (fun plans => (plans.left, plans.right)) ==
            some ({ steps := [steps] }, { steps := [steps] }),
      check "a run with a word that is zero has a plan" (withAddress [] == none),
      check "a run with the address of the next word has a plan" (withAddress [4, 16] == none),
      .all <| [([0, 32], "00 20", "loads from 0x00002000, and the claim names no part of memory that has all of these bytes"),
          ([5, 16], "05 10", "loads from 0x00001005, and the claim names no part of memory that has all of these bytes"),
          ([1, 16], "01 10", "loads from the four bytes at a0 + 1, and no condition says that this is a multiple of 4")].map
        fun (bytes, shown, why) =>
          check s!"a run with another word has a reason: {withAddress bytes}" <| withAddress bytes == some
            (s!"With a0 = 0x00001000, all other registers 0, memory at 0x00001000 = {shown}, all other memory 0, " ++
              s!"the left code gets to instruction 3, 0005a583, which {why}."),
      .all <| settled.map fun (label, c) => check s!"{label}: the solver has something to do" <|
        (question c).any (·.cnf.clauses.any (·.isEmpty)),
      .all <| proved.map fun (label, c) => check s!"{label}: the solver has nothing to do" <|
        (question c).any (!·.cnf.clauses.any (·.isEmpty)),
      ← sideBySide <|
        group (settled ++ proved) (fun _ outcome => outcome matches .proved _) ++
        group refuted (fun c outcome => match outcome with
          | .different input => differs c input
          | _ => false) ++
        refused.flatMap fun (label, c, side, number, word, why) => group [(label, c)] fun _ outcome =>
          let last := s!", the {side} code gets to instruction {number}, {word.toHex}, which {why}."
          match outcome with
          | .failed reason => reason.startsWith "With " && reason.endsWith last
          | _ => false]

end Tests.Cells
