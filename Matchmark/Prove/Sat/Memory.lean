/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory
import Matchmark.Prove.Sat.Index

/-!
# The memory that code uses, in cells

A proof follows the numbers in memory like the numbers in registers. It has a list of cells for that. A cell
is four bytes, or one byte, at an address that is a register's first value plus a constant, so two addresses are
compared without the solver: if they have the same register, the constants decide, and otherwise the conditions
of the claim. Where code loads or stores bytes or halfwords, the cells have one byte.

What a cell may be used for follows from the claim alone:

- A load needs its bytes inside one of the claim's parts. For a halfword or a word, it also needs a condition by
  which its address is a multiple of two or four.
- A store needs the same, a part that may be written, and that no other cell has a byte in common with this one.
- A cell counts at the end, unless every byte of it may differ by the claim.

Where the claim does not say enough, the answer is no, and there is no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- Four bytes of memory, or one. The address is what a register holds at the start, plus a constant. -/
structure Cell where
  reg : Reg
  offset : Word
  /-- four bytes, and not one -/
  word : Bool
  deriving DecidableEq, Repr

/-- The number of bytes. -/
def Cell.size (cell : Cell) : Nat := bif cell.word then 4 else 1

def Cell.address (cell : Cell) (r : Regs) : Word := read r cell.reg + cell.offset

/-- Where the cell is: its address, and the number of its bytes. -/
def Cell.span (cell : Cell) (r : Regs) : Word × Nat := (cell.address r, cell.size)

/-- What the register holds at the start, if a condition says so. -/
def fixedTo (assume : List Cond) (reg : Reg) : Option Word :=
  assume.findSome? fun
    | .eq reg' value => if reg' = reg then some value else none
    | _ => none

/--
The cell at what the register holds, plus this number. Where a condition says what that is, the cell counts
from `x0`, which holds zero. So the same address has the same form, whichever register has it.
-/
def Cell.of (assume : List Cond) (reg : Reg) (offset : Word) (word : Bool) : Cell :=
  match fixedTo assume reg with
  | some value => ⟨0#5, value + offset, word⟩
  | none => ⟨reg, offset, word⟩

/-- The first byte of a part. -/
def firstByte (assume : List Cond) (part : Part) : Cell := .of assume part.reg part.offset false

/-- This many bytes, from the address of the cell on, are in the part. -/
def Cell.inside (cell : Cell) (assume : List Cond) (part : Part) (n : Nat) : Bool :=
  let first := firstByte assume part
  first.reg == cell.reg && decide ((cell.offset - first.offset).toNat + n ≤ part.size)

/-- No byte of the cell is in the part, because of the constants or because of a condition. -/
def Cell.outside (cell : Cell) (assume : List Cond) (part : Part) : Bool :=
  let first := firstByte assume part
  part.size == 0 || (first.reg == cell.reg && decide (cell.size ≤ (first.offset - cell.offset).toNat) &&
    decide (part.size ≤ (cell.offset - first.offset).toNat)) ||
  assume.any fun
    | .apart a b => cell.inside assume a cell.size && b == part || cell.inside assume b cell.size && a == part
    | _ => false

/-- The address is a multiple of `n`. -/
def Cell.aligned (cell : Cell) (assume : List Cond) (n : Nat) : Bool :=
  n == 1 || cell.offset.toNat % n == 0 && (cell.reg == 0#5 || assume.any fun
    | .multipleOf reg m => reg == cell.reg && m % n == 0
    | _ => false)

/-- The code may load this many bytes at the address of the cell, or store them there. -/
def Cell.allowed (cell : Cell) (c : Claim) (store : Bool) (n : Nat) : Bool :=
  cell.aligned c.assume n &&
    c.memory.any fun part => cell.inside c.assume part n && (!store || part.access != .read)

/-- The most bytes that the code may load at once at the address of the cell, or store there: 4, 2, 1 or 0. -/
def Cell.most (cell : Cell) (c : Claim) (store : Bool) : Nat :=
  bif cell.allowed c store 4 then 4 else bif cell.allowed c store 2 then 2 else (cell.allowed c store 1).toNat

/-- Every byte of the cell may differ at the end. -/
def Cell.scratch (cell : Cell) (c : Claim) : Bool :=
  (c.memory.any fun part => part.access == .scratch && cell.inside c.assume part cell.size) &&
    c.memory.all fun part => part.access == .scratch || cell.outside c.assume part

/-- The order in which a proof has its cells: by register, and then by the constant. -/
def Cell.order (cell : Cell) : Nat := cell.reg.toNat * 4294967296 + cell.offset.toNat

/-- The cells are in order from place `low` on, none begins inside another, and none ends behind the last address. -/
def grid (low : Nat) : List Cell → Bool
  | [] => true
  | cell :: rest => Nat.ble low cell.order && Nat.ble (cell.offset.toNat + cell.size) 4294967296 &&
    grid (cell.order + cell.size) rest

/-- The set of those cells for which this is true, as a number: the first cell is the lowest bit. -/
def members (f : Cell → Bool) : List Cell → Nat
  | [] => 0
  | cell :: rest => 2 * members f rest + (f cell).toNat

/--
Pairs of sets. A cell in the first set has no byte in common with any other cell in the second set. In one pair,
both are the cells of one register. In another, they are the cells in the two parts that a condition keeps apart.
-/
def apartSets (c : Claim) (cells : List Cell) : List (Nat × Nat) :=
  (c.memory.map fun part =>
    let own := members (·.reg == (firstByte c.assume part).reg) cells
    (own, own)) ++
  c.assume.flatMap fun
    | .apart a b =>
      let first := members (fun cell => cell.inside c.assume a cell.size) cells
      let second := members (fun cell => cell.inside c.assume b cell.size) cells
      [(first, second), (second, first)]
    | _ => []

/-- By these pairs, cell number `i` has no byte in common with any other one of `all` cells. -/
def isApart (sets : List (Nat × Nat)) (all i : Nat) : Bool :=
  sets.foldl (fun found (own, others) => bif own.testBit i then found ||| others else found) 0 == all

/-- A cell, and what the code may do with it. -/
structure Slot where
  cell : Cell
  /-- the place that tells which row holds what is in the cell, behind the 32 places of the registers -/
  number : Nat
  /-- the most bytes that the code may load at once at this address -/
  load : Nat
  store : Nat

/--
Numbers of the same size in memory, one behind the other, from which a load or store takes the one that its address
names. The address depends on the input. This is only a hint: a proof looks for the cells of the table itself.
-/
structure Table where
  /-- the instruction that loads or stores -/
  index : Nat
  /-- the first number is at what this register holds at the start, plus a constant -/
  reg : Reg
  first : Word
  /-- how many numbers the table has -/
  count : Nat
  deriving DecidableEq, Repr

/-! ## Numbers that the claim gives -/

/--
The bytes that a claim gives numbers for, each as its base register, the distance from what that register holds at the
start, and the number. The distance also finds it, so a table of a thousand bytes is not searched from its start.
-/
abbrev GivenBytes := Index (Nat × Nat × Nat)

/-- With the bytes from this distance on. -/
def GivenBytes.fill (reg : Nat) : (distance : Nat) → List (BitVec 8) → GivenBytes → GivenBytes
  | _, [], t => t
  | distance, byte :: rest, t =>
    ready ((distance + 1) % 4294967296) fun next => fill reg next rest (t.add (reg, distance, byte.toNat) distance)

/-- All bytes that the claim gives numbers for. -/
def givenBytes (c : Claim) : GivenBytes :=
  c.known.foldl (fun t k =>
    let first := Cell.of c.assume k.reg k.offset false
    ready first.reg.toNat fun reg => ready first.offset.toNat fun distance => .fill reg distance k.bytes t) .empty

/-- The number in `n` bytes from this distance on, if the claim gives all of them. The lowest byte comes first. -/
def GivenBytes.number (t : GivenBytes) (reg : Nat) : (distance n : Nat) → Option Nat
  | _, 0 => some 0
  | distance, n + 1 =>
    match Index.first (fun e => e.2.1.beq distance && e.1.beq reg) (t.get distance) with
    | none => none
    | some (_, _, byte) =>
      ready ((distance + 1) % 4294967296) fun next => (t.number reg next n).map fun rest => rest * 256 + byte

/-- What the cell holds at the start, if the claim gives numbers for all of its bytes. -/
def Cell.given (cell : Cell) (t : GivenBytes) : Option Nat :=
  ready cell.offset.toNat fun distance => t.number cell.reg.toNat distance cell.size

/-- The rows of those cells that the claim gives numbers for, with these numbers. The first cell is in row `z`. -/
def givenRows (t : GivenBytes) : (z : Nat) → List Cell → List (Nat × Word)
  | _, [] => []
  | z, cell :: rest =>
    match cell.given t with
    | some value => ready value fun value => (z, .ofNat 32 value) :: givenRows t (z + 1) rest
    | none => givenRows t (z + 1) rest

/-- All cells of a proof. -/
structure Layout where
  /-- the number of registers and cells -/
  width : Nat
  slots : Index Slot
  tables : List Table := []

/--
The number by which a cell is found. Its lowest eight bits choose the list, and neighbours have different ones: the
word at `4 * k` has `k`, and the bytes behind its first one have `k + 64`, `k + 128` and `k + 192`.
-/
def key (base : Nat) (plus : Word) : Nat := plus.toNat * 257 / 4 + base

def layout (c : Claim) (cells : List Cell) : Layout :=
  let grid := grid 0 cells
  let sets := apartSets c cells
  let all := members (fun _ => true) cells
  { width := 32 + cells.length
    slots := cells.zipIdx.foldl (fun t (cell, j) =>
      t.add ⟨cell, 32 + j, cell.most c false, bif grid && isApart sets all j then cell.most c true else 0⟩
        (key cell.reg.toNat cell.offset)) .empty }

/-- The cell at the first value of register number `base`, plus this constant. -/
def Layout.find (l : Layout) (base : Nat) (plus : Word) : Option Slot :=
  Index.first (fun slot => slot.cell.reg.toNat == base && slot.cell.offset == plus) (l.slots.get (key base plus))

/-- The cells of `n` single bytes from this address on. -/
def Layout.bytes (l : Layout) (base : Nat) (plus : Word) : (n : Nat) → Option (List Slot)
  | 0 => some []
  | n + 1 => (l.find base plus).bind fun slot =>
    bif slot.cell.word then none else (l.bytes base (plus + 1#32) n).map (slot :: ·)

/-! ## What this means for the addresses -/

variable {assume : List Cond} {r : Regs}

theorem read_x0 (r : Regs) : read r 0#5 = 0#32 := by simp [RV32.read]

theorem Cell.size_pos (cell : Cell) : 0 < cell.size := by
  unfold Cell.size
  cases cell.word <;> decide

theorem Cell.size_most (cell : Cell) : cell.size ≤ 4 := by
  unfold Cell.size
  cases cell.word <;> decide

theorem Cell.size_mem (cell : Cell) : cell.size ∈ [1, 2, 4] := by
  unfold Cell.size
  cases cell.word <;> decide

theorem Cell.of_address (h : ∀ cond ∈ assume, cond.Holds r) (reg : Reg) (offset : Word) (word : Bool) :
    (Cell.of assume reg offset word).address r = read r reg + offset := by
  unfold Cell.of
  split
  · rename_i value found
    obtain ⟨cond, hc, hf⟩ := List.exists_of_findSome?_eq_some found
    split at hf
    · split at hf
      · rename_i same
        cases hf
        subst same
        have := h _ hc
        simp only [Cond.Holds] at this
        simp [Cell.address, read_x0, this]
      · cases hf
    · cases hf
  · rfl

theorem firstByte_address (h : ∀ cond ∈ assume, cond.Holds r) (part : Part) :
    (firstByte assume part).address r = read r part.reg + part.offset := Cell.of_address h ..

theorem Cell.inside_holds {cell : Cell} {part : Part} {n : Nat} (h : ∀ cond ∈ assume, cond.Holds r)
    (inside : cell.inside assume part n = true) : (part.region r).Has (cell.address r) n := by
  have first := firstByte_address h part
  simp only [Cell.inside, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at inside
  obtain ⟨same, inside⟩ := inside
  simp only [Region.Has, Part.region, ← first, Cell.address, same]
  rwa [add_sub_add]

/-- Each byte is in the part. -/
theorem Cell.inside_byte {cell : Cell} {part : Part} {n : Nat} (h : ∀ cond ∈ assume, cond.Holds r)
    (inside : cell.inside assume part n = true) {address : Word}
    (here : (address - cell.address r).toNat < n) : (part.region r).Has address 1 := by
  have := inside_holds h inside
  simp only [Region.Has] at this ⊢
  rw [sub_split _ (cell.address r), BitVec.toNat_add]
  exact Nat.le_trans (Nat.succ_le_succ (Nat.mod_le ..))
    (Nat.le_trans (Nat.add_lt_add_right here _) (Nat.add_comm .. ▸ this))

theorem Cell.outside_holds {cell : Cell} {part : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (outside : cell.outside assume part = true) {address : Word}
    (here : (address - cell.address r).toNat < cell.size) : ¬ (part.region r).Has address 1 := by
  have first := firstByte_address h part
  simp only [Cell.outside, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true] at outside
  rcases outside with (none | ⟨⟨same, before⟩, behind⟩) | ⟨cond, hc, kept⟩
  · simp only [Region.Has, Part.region, none]
    exact Nat.not_succ_le_zero _
  · simp only [Region.Has, Part.region, ← first, Cell.address, same] at here ⊢
    rw [sub_split _ (read r cell.reg + cell.offset), add_sub_add, toNat_near_add here before]
    exact Nat.not_le.2 (Nat.lt_succ_of_le (Nat.le_trans behind (Nat.le_add_left ..)))
  · intro has
    split at kept
    · rename_i a b
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at kept
      rcases kept with ⟨inside, rfl⟩ | ⟨inside, rfl⟩
      · exact h _ hc address ⟨inside_byte h inside here, has⟩
      · exact h _ hc address ⟨has, inside_byte h inside here⟩
    · cases kept

theorem Cell.aligned_holds {cell : Cell} {n : Nat} (h : ∀ cond ∈ assume, cond.Holds r) (hn : n ∣ 4294967296)
    (aligned : cell.aligned assume n = true) : (cell.address r).toNat % n = 0 := by
  simp only [Cell.aligned, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at aligned
  rcases aligned with rfl | ⟨offset, base⟩
  · exact Nat.mod_one _
  · have base : (read r cell.reg).toNat % n = 0 := by
      rcases base with zero | ⟨cond, hc, hm⟩
      · rw [zero, read_x0]
        exact Nat.zero_mod _
      · split at hm
        · rename_i reg m
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          obtain ⟨rfl, hm⟩ := hm
          have := h _ hc
          simp only [Cond.Holds] at this
          exact Nat.mod_eq_zero_of_dvd
            (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero this))
        · cases hm
    rw [Cell.address, BitVec.toNat_add]
    exact (Nat.mod_mod_of_dvd _ hn).trans
      (Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero base) (Nat.dvd_of_mod_eq_zero offset)))

theorem Cell.allowed_holds {cell : Cell} {c : Claim} {store : Bool} {n : Nat} (h : c.Meets r)
    (hn : n ∣ 4294967296) (ok : cell.allowed c store n = true) :
    RV32.allowed (c.parts r) (cell.address r) n store = true := by
  simp only [Cell.allowed, Bool.and_eq_true, List.any_eq_true] at ok
  obtain ⟨aligned, part, hp, inside, write⟩ := ok
  simp only [RV32.allowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Claim.parts, List.mem_map]
  exact ⟨aligned_holds h hn aligned, _, ⟨part, hp, rfl⟩, inside_holds h inside, write⟩

/-- Where code may load or store `n` bytes, it may also do so with fewer. -/
theorem allowed_less {parts : List Region} {address : Word} {store : Bool} {m n : Nat} (divides : m ∣ n) (le : m ≤ n)
    (ok : RV32.allowed parts address n store = true) : RV32.allowed parts address m store = true := by
  simp only [RV32.allowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ok ⊢
  obtain ⟨aligned, part, hp, has, write⟩ := ok
  exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans divides (Nat.dvd_of_mod_eq_zero aligned)), part, hp,
    Nat.le_trans (Nat.add_le_add_left le _) has, write⟩

theorem Cell.most_holds {cell : Cell} {c : Claim} {store : Bool} {n : Nat} (h : c.Meets r) (hn : n ∈ [1, 2, 4])
    (le : n ≤ cell.most c store) : RV32.allowed (c.parts r) (cell.address r) n store = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  unfold Cell.most at le
  cases four : cell.allowed c store 4 with
  | true =>
    have ok := allowed_holds h (by decide) four
    rcases hn with rfl | rfl | rfl
    · exact allowed_less (by decide) (by decide) ok
    · exact allowed_less (by decide) (by decide) ok
    · exact ok
  | false =>
    rw [four, Bool.cond_false] at le
    cases two : cell.allowed c store 2 with
    | true =>
      have ok := allowed_holds h (by decide) two
      rw [two, Bool.cond_true] at le
      rcases hn with rfl | rfl | rfl
      · exact allowed_less (by decide) (by decide) ok
      · exact ok
      · exact absurd le (by decide)
    | false =>
      rw [two, Bool.cond_false] at le
      cases one : cell.allowed c store 1 with
      | true =>
        rw [one] at le
        rcases hn with rfl | rfl | rfl
        · exact allowed_holds h (by decide) one
        · exact absurd le (by decide)
        · exact absurd le (by decide)
      | false =>
        rw [one] at le
        rcases hn with rfl | rfl | rfl <;> exact absurd le (by decide)

theorem Cell.scratch_holds {cell : Cell} {c : Claim} (h : c.Meets r) (scratch : cell.scratch c = true)
    {address : Word} (here : (address - cell.address r).toNat < cell.size) : c.mayDifferAt r address := by
  simp only [Cell.scratch, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at scratch
  obtain ⟨⟨part, hp, _, inside⟩, others⟩ := scratch
  exact ⟨⟨part, hp, inside_byte h inside here⟩, fun part hp has =>
    (others part hp).resolve_right fun outside => outside_holds h outside here has⟩

theorem grid_mem {cells : List Cell} {low : Nat} (h : grid low cells = true) :
    ∀ a ∈ cells, low ≤ a.order ∧ a.offset.toNat + a.size ≤ 4294967296 := by
  induction cells generalizing low with
  | nil => exact fun _ ha => nomatch ha
  | cons first rest ih =>
    simp only [grid, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨less, room⟩, h⟩ := h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨less, room⟩
    · exact ⟨Nat.le_trans less (Nat.le_trans (Nat.le_add_right ..) (ih h a ha).1), (ih h a ha).2⟩

theorem grid_less {cells : List Cell} {low : Nat} (h : grid low cells = true) {i j : Nat} {a b : Cell} (hij : i < j)
    (ha : cells[i]? = some a) (hb : cells[j]? = some b) : a.order + a.size ≤ b.order := by
  induction cells generalizing low i j with
  | nil => cases ha
  | cons first rest ih =>
    simp only [grid, Bool.and_eq_true] at h
    cases j with
    | zero => cases hij
    | succ j =>
      cases i with
      | zero =>
        cases Option.some.inj ha
        exact (grid_mem h.2 b (List.mem_of_getElem? hb)).1
      | succ i => exact ih h.2 (Nat.lt_of_succ_lt_succ hij) ha hb

/-- If the first number is not below the second one, their difference is the one of the numbers. -/
theorem toNat_sub_above {x y : Word} (h : x.toNat ≤ y.toNat) : (y - x).toNat = y.toNat - x.toNat := by
  have all : 4294967296 - x.toNat + y.toNat = y.toNat - x.toNat + 4294967296 :=
    (congrArg (4294967296 - x.toNat + ·) (Nat.add_sub_cancel' h).symm).trans <| (Nat.add_assoc ..).symm.trans <|
      (congrArg (· + (y.toNat - x.toNat)) (Nat.sub_add_cancel (Nat.le_of_lt x.isLt))).trans (Nat.add_comm ..)
  rw [BitVec.toNat_sub]
  exact (congrArg (· % 4294967296) all).trans <| (Nat.add_mod_right ..).trans <|
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) y.isLt)

/-- If `m` bytes at `x` end before `y`, and `n` bytes at `y` end before the last address, they have none in common. -/
theorem far_apart {x y : Word} {m n : Nat} (before : x.toNat + m ≤ y.toNat) (some : 0 < m)
    (room : y.toNat + n ≤ 4294967296) : m ≤ (y - x).toNat ∧ n ≤ (x - y).toNat := by
  have less : x.toNat < y.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right some) before
  constructor
  · rw [toNat_sub_above (Nat.le_of_lt less)]
    exact Nat.le_sub_of_add_le' before
  · have wraps : 4294967296 - y.toNat + x.toNat < 4294967296 :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left less _) (Nat.sub_add_cancel (Nat.le_of_lt y.isLt))
    rw [BitVec.toNat_sub]
    exact Nat.le_trans (Nat.le_trans (Nat.le_sub_of_add_le' room) (Nat.le_add_right ..))
      (Nat.le_of_eq (Nat.mod_eq_of_lt wraps).symm)

/-- Two cells of one register have no byte in common. -/
theorem grid_apart {cells : List Cell} (h : grid 0 cells = true) {i j : Nat} {a b : Cell} (hij : i < j)
    (ha : cells[i]? = some a) (hb : cells[j]? = some b) (same : a.reg = b.reg) :
    a.size ≤ (b.address r - a.address r).toNat ∧ b.size ≤ (a.address r - b.address r).toNat := by
  have before := grid_less h hij ha hb
  rw [Cell.order, Cell.order, same, Nat.add_assoc] at before
  rw [Cell.address, Cell.address, same, add_sub_add, add_sub_add]
  exact far_apart (Nat.le_of_add_le_add_left before) a.size_pos (grid_mem h b (List.mem_of_getElem? hb)).2

/-- Two cells in parts that a condition keeps apart have no byte in common. -/
theorem Cell.apart_holds {a b : Cell} {p q : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (apart : ∀ address, ¬ ((p.region r).Has address 1 ∧ (q.region r).Has address 1))
    (ha : a.inside assume p a.size = true) (hb : b.inside assume q b.size = true) :
    a.size ≤ (b.address r - a.address r).toNat ∧ b.size ≤ (a.address r - b.address r).toNat := by
  have own (x : Word) {n : Nat} (some : 0 < n) : (x - x).toNat < n := by simpa using some
  exact ⟨Nat.not_lt.1 fun near => apart _ ⟨inside_byte h ha near, inside_byte h hb (own _ b.size_pos)⟩,
    Nat.not_lt.1 fun near => apart _ ⟨inside_byte h ha (own _ a.size_pos), inside_byte h hb near⟩⟩

theorem testBit_members {f : Cell → Bool} {cells : List Cell} {i : Nat} :
    (members f cells).testBit i = true ↔ ∃ cell, cells[i]? = some cell ∧ f cell = true := by
  induction cells generalizing i with
  | nil => simp [members]
  | cons first rest ih =>
    cases i with
    | zero => cases h : f first <;> simp [members, h, Nat.testBit_zero]
    | succ i =>
      have half : (2 * members f rest + (f first).toNat) / 2 = members f rest := by
        have := (f first).toNat_le
        omega
      rw [members, Nat.testBit_succ, half, ih]
      rfl

theorem isApart_holds {sets : List (Nat × Nat)} {all i j : Nat} (h : isApart sets all i = true)
    (hj : all.testBit j = true) :
    ∃ own others, (own, others) ∈ sets ∧ own.testBit i = true ∧ others.testBit j = true := by
  have fold (sets : List (Nat × Nat)) (found : Nat) :
      (sets.foldl (fun found (own, others) => bif own.testBit i then found ||| others else found) found).testBit j =
        true → found.testBit j = true ∨
          ∃ own others, (own, others) ∈ sets ∧ own.testBit i = true ∧ others.testBit j = true := by
    induction sets generalizing found with
    | nil => exact .inl
    | cons first rest ih =>
      intro h
      rcases ih _ h with h | ⟨own, others, member, h⟩
      · cases mine : first.1.testBit i <;> simp only [mine, Bool.cond_true, Bool.cond_false] at h
        · exact .inl h
        · rw [Nat.testBit_or, Bool.or_eq_true] at h
          exact h.imp id fun h => ⟨_, _, .head _, mine, h⟩
      · exact .inr ⟨own, others, .tail _ member, h⟩
  rw [isApart, beq_iff_eq] at h
  exact (fold sets 0 (h ▸ hj)).resolve_left (by simp)

/-- What the slot says is true, if these are the addresses of the cells, and how many bytes each cell has. -/
structure Slot.Holds (slot : Slot) (parts : List Region) (r : Regs) (cells : List (Word × Nat)) : Prop where
  number : 32 ≤ slot.number
  address : cells[slot.number - 32]? = some (slot.cell.address r, slot.cell.size)
  load : ∀ n ∈ [1, 2, 4], n ≤ slot.load → allowed parts (slot.cell.address r) n false = true
  store : ∀ n ∈ [1, 2, 4], n ≤ slot.store → allowed parts (slot.cell.address r) n true = true
  /-- a store changes no other cell -/
  apart : 0 < slot.store → ∀ i a n, i ≠ slot.number - 32 → cells[i]? = some (a, n) →
    slot.cell.size ≤ (a - slot.cell.address r).toNat ∧ n ≤ (slot.cell.address r - a).toNat

structure Layout.Holds (l : Layout) (parts : List Region) (r : Regs) (cells : List (Word × Nat)) : Prop where
  width : l.width = 32 + cells.length
  slots : ∀ slot ∈ l.slots, slot.Holds parts r cells

/-- Each of these bytes holds its number, with these registers and this memory. -/
def GivenBytes.Hold (t : GivenBytes) (r : Regs) (m : Mem) : Prop :=
  ∀ reg distance byte, (reg, distance, byte) ∈ t →
    (m (read r (.ofNat 5 reg) + .ofNat 32 distance)).toNat = byte

theorem next_word (distance : Nat) :
    BitVec.ofNat 32 ((distance + 1) % 4294967296) = BitVec.ofNat 32 distance + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem GivenBytes.fill_holds {r : Regs} {m : Mem} {reg : Nat} {bytes : List (BitVec 8)} :
    ∀ {distance : Nat} {t : GivenBytes}, t.Hold r m →
      (∀ i byte, bytes[i]? = some byte → m (read r (.ofNat 5 reg) + (.ofNat 32 distance + .ofNat 32 i)) = byte) →
      (GivenBytes.fill reg distance bytes t).Hold r m := by
  induction bytes with
  | nil => exact fun ht _ => ht
  | cons byte rest ih =>
    intro distance t ht here
    rw [GivenBytes.fill, ready_eq]
    refine ih (fun reg' distance' byte' h => ?_) (fun i other hi => ?_)
    · rcases Index.mem_add h with same | h
      · cases same
        have := here 0 byte rfl
        rw [BitVec.add_zero] at this
        rw [this]
      · exact ht _ _ _ h
    · have := here (i + 1) other hi
      rwa [next_word, BitVec.add_assoc, BitVec.add_comm 1#32, ← BitVec.ofNat_add]

/-- The bytes that the claim gives hold their numbers in every input that counts. -/
theorem givenBytes_hold {c : Claim} {s : RV32.State} (allows : c.Allows s) : (givenBytes c).Hold s.regs s.mem := by
  have start : GivenBytes.Hold .empty s.regs s.mem := fun _ _ _ h => absurd h Index.not_mem_empty
  have fold (known : List Known) (inside : ∀ k ∈ known, k ∈ c.known) (t : GivenBytes) (ht : t.Hold s.regs s.mem) :
      GivenBytes.Hold (known.foldl (fun t k =>
        let first := Cell.of c.assume k.reg k.offset false
        ready first.reg.toNat fun reg => ready first.offset.toNat fun distance => .fill reg distance k.bytes t) t)
        s.regs s.mem := by
    induction known generalizing t with
    | nil => exact ht
    | cons k known ih =>
      refine ih (fun k hk => inside k (List.mem_cons_of_mem _ hk)) _ ?_
      simp only [ready_eq]
      refine GivenBytes.fill_holds ht fun i byte hi => ?_
      have first := Cell.of_address allows.meets k.reg k.offset false
      rw [Cell.address] at first
      have := allows.2 k (inside k List.mem_cons_self) (byte, i) (List.mem_zipIdx_iff_getElem?.2 hi)
      simp only at this
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, first]
  exact fold c.known (fun _ h => h) .empty start

theorem word_of_bytes (rest : Nat) (byte : BitVec 8) :
    (BitVec.ofNat 32 rest) <<< 8 ||| byte.setWidth 32 = BitVec.ofNat 32 (rest * 256 + byte.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have small := byte.isLt
  have join : rest * 256 + byte.toNat = rest <<< 8 ||| byte.toNat := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
  rw [join]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < 32 <;> by_cases h' : 8 ≤ i <;> simp [h, h']
  rw [decide_eq_true (by omega : i - 8 < 32), Bool.true_and]

theorem GivenBytes.number_holds {t : GivenBytes} {r : Regs} {m : Mem} (ht : t.Hold r m) {reg n : Nat} :
    ∀ {distance value : Nat}, t.number reg distance n = some value →
      readMem m (read r (.ofNat 5 reg) + .ofNat 32 distance) n = .ofNat 32 value := by
  induction n with
  | zero => intro _ _ h; cases h; rfl
  | succ n ih =>
    intro distance value h
    rw [GivenBytes.number] at h
    split at h
    · cases h
    · rename_i found
      obtain ⟨here, there⟩ := Index.of_first found
      simp only [Bool.and_eq_true, Nat.beq_eq] at here
      obtain ⟨rfl, rfl⟩ := here
      have byte := ht _ _ _ (Index.mem_of_mem_get there)
      rw [ready_eq] at h
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have := ih hr
      rw [next_word, ← BitVec.add_assoc] at this
      rw [readMem, this, word_of_bytes, byte]

/-- A cell that the claim gives numbers for holds them in every input that counts. -/
theorem Cell.given_holds {c : Claim} {s : RV32.State} (allows : c.Allows s) {cell : Cell} {value : Nat}
    (h : cell.given (givenBytes c) = some value) :
    readMem s.mem (cell.address s.regs) cell.size = .ofNat 32 value := by
  rw [Cell.given, ready_eq] at h
  have := GivenBytes.number_holds (givenBytes_hold allows) h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem givenRows_mem {t : GivenBytes} {first z : Nat} {value : Word} {cells : List Cell}
    (h : (z, value) ∈ givenRows t first cells) : ∃ j cell number, cells[j]? = some cell ∧
      cell.given t = some number ∧ value = .ofNat 32 number ∧ z = first + j := by
  induction cells generalizing first with
  | nil => cases h
  | cons cell rest ih =>
    unfold givenRows at h
    split at h
    · rename_i number found
      rw [ready_eq] at h
      rcases List.mem_cons.1 h with same | h
      · cases same
        exact ⟨0, cell, number, rfl, found, rfl, rfl⟩
      · obtain ⟨j, other, number, hj, given, same, rfl⟩ := ih h
        exact ⟨j + 1, other, number, hj, given, same, Nat.add_right_comm ..⟩
    · obtain ⟨j, other, number, hj, given, same, rfl⟩ := ih h
      exact ⟨j + 1, other, number, hj, given, same, Nat.add_right_comm ..⟩

theorem Layout.Holds.find {l : Layout} {parts : List Region} {cells : List (Word × Nat)} {base : Nat} {plus : Word}
    {slot : Slot} (h : l.Holds parts r cells) (found : l.find base plus = some slot) :
    slot.Holds parts r cells ∧ slot.cell.reg.toNat = base ∧ slot.cell.offset = plus := by
  have ⟨here, there⟩ := Index.of_first found
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  exact ⟨h.slots _ (Index.mem_of_mem_get there), here⟩

theorem Layout.Holds.bytes {l : Layout} {parts : List Region} {cells : List (Word × Nat)} {base n : Nat} {plus : Word}
    {slots : List Slot} (h : l.Holds parts r cells) (found : l.bytes base plus n = some slots) :
    slots.length = n ∧ ∀ k slot, slots[k]? = some slot → slot.Holds parts r cells ∧ slot.cell.size = 1 ∧
      slot.cell.reg.toNat = base ∧ slot.cell.offset = plus + .ofNat 32 k := by
  induction n generalizing plus slots with
  | zero => cases found; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | succ n ih =>
    obtain ⟨slot, hs, found⟩ := Option.bind_eq_some_iff.1 found
    cases word : slot.cell.word with
    | true => rw [word] at found; cases found
    | false =>
      rw [word, Bool.cond_false] at found
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 found
      obtain ⟨long, others⟩ := ih hr
      refine ⟨congrArg (· + 1) long, fun k other hk => ?_⟩
      cases k with
      | zero =>
        cases hk
        obtain ⟨holds, reg, offset⟩ := h.find hs
        exact ⟨holds, by rw [Cell.size, word, Bool.cond_false], reg, offset.trans (BitVec.add_zero _).symm⟩
      | succ k =>
        obtain ⟨holds, size, reg, offset⟩ := others k other hk
        exact ⟨holds, size, reg, offset.trans (add_next plus k).symm⟩

theorem layout_holds {c : Claim} (allows : c.Meets r) (cells : List Cell) :
    (layout c cells).Holds (c.parts r) r (cells.map (·.span r)) := by
  have from_list {α β : Type} (f : α → β) (n : α → Nat) (all : List α) (t : Index β) :
      ∀ b ∈ all.foldl (fun t a => t.add (f a) (n a)) t, b ∈ t ∨ ∃ a ∈ all, b = f a := by
    induction all generalizing t with
    | nil => exact fun b hb => .inl hb
    | cons a rest ih =>
      intro b hb
      rcases ih _ b hb with hb | ⟨a', ha', rfl⟩
      · rcases Index.mem_add hb with rfl | hb
        · exact .inr ⟨a, .head _, rfl⟩
        · exact .inl hb
      · exact .inr ⟨a', .tail _ ha', rfl⟩
  refine ⟨by simp [layout], fun slot hs => ?_⟩
  rcases from_list _ _ _ _ slot hs with hs | ⟨⟨cell, j⟩, hj, rfl⟩
  · exact absurd hs Index.not_mem_empty
  · have here : cells[j]? = some cell := List.mem_zipIdx_iff_getElem?.1 hj
    refine ⟨Nat.le_add_right .., by simp [here, Cell.span], fun n hn le => cell.most_holds allows hn le,
      fun n hn le => ?_, fun ok i a n hi ha => ?_⟩
    · cases both : grid 0 cells && isApart (apartSets c cells) (members (fun _ => true) cells) j with
      | true =>
        rw [both, Bool.cond_true] at le
        exact cell.most_holds allows hn le
      | false =>
        rw [both, Bool.cond_false] at le
        cases Nat.le_zero.1 le
        exact absurd hn (by decide)
    · cases both : grid 0 cells && isApart (apartSets c cells) (members (fun _ => true) cells) j with
      | true =>
        obtain ⟨grid, apart⟩ := Bool.and_eq_true_iff.1 both
        simp only [Nat.add_sub_cancel_left] at hi
        simp only [List.getElem?_map, Option.map_eq_some_iff, Cell.span, Prod.mk.injEq] at ha
        obtain ⟨other, ho, rfl, rfl⟩ := ha
        obtain ⟨own, others, member, mine, its⟩ := isApart_holds apart (testBit_members.2 ⟨other, ho, rfl⟩)
        simp only [apartSets, List.mem_append, List.mem_map, List.mem_flatMap] at member
        rcases member with ⟨part, -, equal⟩ | ⟨cond, hc, member⟩
        · cases equal
          obtain ⟨_, found, mine⟩ := testBit_members.1 mine
          cases here.symm.trans found
          obtain ⟨_, found, its⟩ := testBit_members.1 its
          cases ho.symm.trans found
          have same := (beq_iff_eq.1 its).trans (beq_iff_eq.1 mine).symm
          rcases Nat.lt_or_gt_of_ne hi with less | less
          · exact (grid_apart grid less ho here same).symm
          · exact grid_apart grid less here ho same.symm
        · split at member
          · rename_i p q
            simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
            rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            all_goals
              obtain ⟨_, found, mine⟩ := testBit_members.1 mine
              cases here.symm.trans found
              obtain ⟨_, found, its⟩ := testBit_members.1 its
              cases ho.symm.trans found
            · exact Cell.apart_holds allows (allows _ hc) mine its
            · exact (Cell.apart_holds allows (allows _ hc) its mine).symm
          · cases member
      | false =>
        rw [both, Bool.cond_false] at ok
        cases ok

end Matchmark.Prove.Sat
