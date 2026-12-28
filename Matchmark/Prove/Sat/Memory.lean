/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory
import Matchmark.Prove.Sat.Index

/-!
# The memory that code uses, four bytes at a time

A proof follows the numbers in memory like the numbers in registers. It has a list of cells for that. A cell
is four bytes at an address that is a register's first value plus a constant, so two addresses are compared
without the solver: if they have the same register, the constants decide, and otherwise the conditions of the claim.

What a cell may be used for follows from the claim alone:

- A load needs the cell inside one of the claim's parts, and a condition by which its address is a multiple
  of four.
- A store needs a part that may be written as well, and that no other cell has a byte in common with this one.
- A cell counts at the end, unless every byte of it may differ by the claim.

Where the claim does not say enough, the answer is no, and there is no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- Four bytes of memory. The address is what a register holds at the start, plus a constant. -/
structure Cell where
  reg : Reg
  offset : Word
  deriving DecidableEq, Repr

def Cell.address (cell : Cell) (r : Regs) : Word := read r cell.reg + cell.offset

/-- What the register holds at the start, if a condition says so. -/
def fixedTo (assume : List Cond) (reg : Reg) : Option Word :=
  assume.findSome? fun
    | .eq reg' value => if reg' = reg then some value else none
    | _ => none

/--
The cell at what the register holds, plus this number. Where a condition says what that is, the cell counts
from `x0`, which holds zero. So the same address has the same form, whichever register has it.
-/
def Cell.of (assume : List Cond) (reg : Reg) (offset : Word) : Cell :=
  match fixedTo assume reg with
  | some value => ⟨0#5, value + offset⟩
  | none => ⟨reg, offset⟩

/-- All four bytes are in the part. -/
def Cell.inside (cell : Cell) (assume : List Cond) (part : Part) : Bool :=
  let first := Cell.of assume part.reg part.offset
  first.reg == cell.reg && decide ((cell.offset - first.offset).toNat + 4 ≤ part.size)

/-- None of the four bytes is in the part, because of the constants or because of a condition. -/
def Cell.outside (cell : Cell) (assume : List Cond) (part : Part) : Bool :=
  let first := Cell.of assume part.reg part.offset
  part.size == 0 || (first.reg == cell.reg && decide (4 ≤ (first.offset - cell.offset).toNat) &&
    decide (part.size ≤ (cell.offset - first.offset).toNat)) ||
  assume.any fun
    | .apart a b => cell.inside assume a && b == part || cell.inside assume b && a == part
    | _ => false

/-- The address is a multiple of four. -/
def Cell.aligned (cell : Cell) (assume : List Cond) : Bool :=
  cell.offset.toNat % 4 == 0 && (cell.reg == 0#5 || assume.any fun
    | .multipleOf reg n => reg == cell.reg && n % 4 == 0
    | _ => false)

/-- The code may load the cell, or store to it. -/
def Cell.allowed (cell : Cell) (c : Claim) (store : Bool) : Bool :=
  cell.aligned c.assume &&
    c.memory.any fun part => cell.inside c.assume part && (!store || part.access != .read)

/-- Every byte of the cell may differ at the end. -/
def Cell.scratch (cell : Cell) (c : Claim) : Bool :=
  (c.memory.any fun part => part.access == .scratch && cell.inside c.assume part) &&
    c.memory.all fun part => part.access == .scratch || cell.outside c.assume part

/-- The order in which a proof has its cells: by register, and then by the constant. -/
def Cell.order (cell : Cell) : Nat := cell.reg.toNat * 4294967296 + cell.offset.toNat

/-- Each cell begins at a multiple of four from its register, and they are in order from place `low` on. -/
def grid (low : Nat) : List Cell → Bool
  | [] => true
  | cell :: rest => cell.offset.toNat % 4 == 0 && Nat.ble low cell.order && grid (cell.order + 1) rest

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
    let own := members (·.reg == (Cell.of c.assume part.reg part.offset).reg) cells
    (own, own)) ++
  c.assume.flatMap fun
    | .apart a b =>
      let first := members (·.inside c.assume a) cells
      let second := members (·.inside c.assume b) cells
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
  load : Bool
  store : Bool

/-- All cells of a proof. -/
structure Layout where
  /-- the number of registers and cells -/
  width : Nat
  slots : Index Slot

/-- The number by which a cell is found: neighbours have different ones. -/
def key (base : Nat) (plus : Word) : Nat := plus.toNat / 4 + base

def layout (c : Claim) (cells : List Cell) : Layout :=
  let grid := grid 0 cells
  let sets := apartSets c cells
  let all := members (fun _ => true) cells
  { width := 32 + cells.length
    slots := cells.zipIdx.foldl (fun t (cell, j) =>
      t.add ⟨cell, 32 + j, cell.allowed c false, grid && isApart sets all j && cell.allowed c true⟩
        (key cell.reg.toNat cell.offset)) .empty }

/-- The cell at the first value of register number `base`, plus this constant. -/
def Layout.find (l : Layout) (base : Nat) (plus : Word) : Option Slot :=
  (l.slots.get (key base plus)).find? fun slot =>
    slot.cell.reg.toNat == base && slot.cell.offset == plus

/-! ## What this means for the addresses -/

variable {assume : List Cond} {r : Regs}

theorem read_x0 (r : Regs) : read r 0#5 = 0#32 := by simp [RV32.read]

theorem Cell.of_address (h : ∀ cond ∈ assume, cond.Holds r) (reg : Reg) (offset : Word) :
    (Cell.of assume reg offset).address r = read r reg + offset := by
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

theorem Cell.inside_holds {cell : Cell} {part : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (inside : cell.inside assume part = true) : (part.region r).Has (cell.address r) 4 := by
  have first := Cell.of_address h part.reg part.offset
  simp only [Cell.inside, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at inside
  obtain ⟨same, inside⟩ := inside
  simp only [Region.Has, Part.region, ← first, Cell.address, same]
  rwa [add_sub_add]

/-- Each byte of the cell is in the part. -/
theorem Cell.inside_byte {cell : Cell} {part : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (inside : cell.inside assume part = true) {address : Word}
    (here : (address - cell.address r).toNat < 4) : (part.region r).Has address 1 := by
  have := inside_holds h inside
  simp only [Region.Has] at this ⊢
  rw [sub_split _ (cell.address r), BitVec.toNat_add]
  exact Nat.le_trans (Nat.succ_le_succ (Nat.mod_le ..)) (by omega)

theorem Cell.outside_holds {cell : Cell} {part : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (outside : cell.outside assume part = true) {address : Word}
    (here : (address - cell.address r).toNat < 4) : ¬ (part.region r).Has address 1 := by
  have first := Cell.of_address h part.reg part.offset
  simp only [Cell.outside, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true] at outside
  rcases outside with (none | ⟨⟨same, before⟩, behind⟩) | ⟨cond, hc, kept⟩
  · simp only [Region.Has, Part.region]
    omega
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

theorem Cell.aligned_holds {cell : Cell} (h : ∀ cond ∈ assume, cond.Holds r)
    (aligned : cell.aligned assume = true) : (cell.address r).toNat % 4 = 0 := by
  simp only [Cell.aligned, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at aligned
  obtain ⟨four, base⟩ := aligned
  have base : (read r cell.reg).toNat % 4 = 0 := by
    rcases base with zero | ⟨cond, hc, hm⟩
    · simp [zero, read_x0]
    · split at hm
      · rename_i reg n
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨rfl, hn⟩ := hm
        have := h _ hc
        simp only [Cond.Holds] at this
        exact Nat.mod_eq_zero_of_dvd
          (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hn) (Nat.dvd_of_mod_eq_zero this))
      · cases hm
  simp only [Cell.address, BitVec.toNat_add]
  omega

theorem Cell.allowed_holds {cell : Cell} {c : Claim} {store : Bool} (h : c.Allows r)
    (ok : cell.allowed c store = true) : RV32.allowed (c.parts r) (cell.address r) 4 store = true := by
  simp only [Cell.allowed, Bool.and_eq_true, List.any_eq_true] at ok
  obtain ⟨aligned, part, hp, inside, write⟩ := ok
  simp only [RV32.allowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Claim.parts, List.mem_map]
  exact ⟨aligned_holds h aligned, _, ⟨part, hp, rfl⟩, inside_holds h inside, write⟩

theorem Cell.scratch_holds {cell : Cell} {c : Claim} (h : c.Allows r) (scratch : cell.scratch c = true)
    {address : Word} (here : (address - cell.address r).toNat < 4) : c.mayDifferAt r address := by
  simp only [Cell.scratch, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at scratch
  obtain ⟨⟨part, hp, _, inside⟩, others⟩ := scratch
  exact ⟨⟨part, hp, inside_byte h inside here⟩, fun part hp has =>
    (others part hp).resolve_right fun outside => outside_holds h outside here has⟩

theorem grid_mem {cells : List Cell} {low : Nat} (h : grid low cells = true) :
    ∀ a ∈ cells, a.offset.toNat % 4 = 0 ∧ low ≤ a.order := by
  induction cells generalizing low with
  | nil => exact fun _ ha => nomatch ha
  | cons first rest ih =>
    simp only [grid, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
    obtain ⟨⟨four, less⟩, h⟩ := h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨four, less⟩
    · exact ⟨(ih h a ha).1, Nat.le_trans less (Nat.le_of_lt (ih h a ha).2)⟩

theorem grid_less {cells : List Cell} {low : Nat} (h : grid low cells = true) {i j : Nat} {a b : Cell} (hij : i < j)
    (ha : cells[i]? = some a) (hb : cells[j]? = some b) : a.order < b.order := by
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
        exact (grid_mem h.2 b (List.mem_of_getElem? hb)).2
      | succ i => exact ih h.2 (Nat.lt_of_succ_lt_succ hij) ha hb

/-- Two cells of one register have no byte in common. -/
theorem grid_apart {cells : List Cell} (h : grid 0 cells = true) {i j : Nat} {a b : Cell} (hij : i ≠ j)
    (ha : cells[i]? = some a) (hb : cells[j]? = some b) (same : a.reg = b.reg) :
    4 ≤ (a.address r - b.address r).toNat := by
  have differ : a.offset ≠ b.offset := by
    intro equal
    have equal : a.order = b.order := by rw [Cell.order, Cell.order, same, equal]
    rcases Nat.lt_or_gt_of_ne hij with hij | hij
    · exact absurd equal (Nat.ne_of_lt (grid_less h hij ha hb))
    · exact absurd equal (Nat.ne_of_gt (grid_less h hij hb ha))
  rw [Cell.address, Cell.address, same, add_sub_add]
  exact four_apart (grid_mem h a (List.mem_of_getElem? ha)).1 (grid_mem h b (List.mem_of_getElem? hb)).1 differ

/-- Two cells in parts that a condition keeps apart have no byte in common. -/
theorem Cell.apart_holds {a b : Cell} {p q : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (apart : ∀ address, ¬ ((p.region r).Has address 1 ∧ (q.region r).Has address 1))
    (ha : a.inside assume p = true) (hb : b.inside assume q = true) :
    4 ≤ (a.address r - b.address r).toNat ∧ 4 ≤ (b.address r - a.address r).toNat := by
  have own (x : Word) : (x - x).toNat < 4 := by simp
  exact ⟨Nat.not_lt.1 fun near => apart _ ⟨inside_byte h ha (own _), inside_byte h hb near⟩,
    Nat.not_lt.1 fun near => apart _ ⟨inside_byte h ha near, inside_byte h hb (own _)⟩⟩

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

/-- What the slot says is true, if these are the addresses of the cells. -/
structure Slot.Holds (slot : Slot) (parts : List Region) (r : Regs) (cells : List Word) : Prop where
  number : 32 ≤ slot.number
  address : cells[slot.number - 32]? = some (slot.cell.address r)
  load : slot.load = true → allowed parts (slot.cell.address r) 4 false = true
  store : slot.store = true → allowed parts (slot.cell.address r) 4 true = true
  /-- a store changes no other cell -/
  apart : slot.store = true → ∀ i a, i ≠ slot.number - 32 → cells[i]? = some a →
    4 ≤ (a - slot.cell.address r).toNat ∧ 4 ≤ (slot.cell.address r - a).toNat

structure Layout.Holds (l : Layout) (parts : List Region) (r : Regs) (cells : List Word) : Prop where
  width : l.width = 32 + cells.length
  slots : ∀ slot ∈ l.slots, slot.Holds parts r cells

theorem Layout.Holds.find {l : Layout} {parts : List Region} {cells : List Word} {base : Nat} {plus : Word}
    {slot : Slot} (h : l.Holds parts r cells) (found : l.find base plus = some slot) :
    slot.Holds parts r cells ∧ slot.cell.reg.toNat = base ∧ slot.cell.offset = plus := by
  have here := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  exact ⟨h.slots _ (Index.mem_of_mem_get (List.mem_of_find?_eq_some found)), here⟩

theorem layout_holds {c : Claim} (allows : c.Allows r) (cells : List Cell) :
    (layout c cells).Holds (c.parts r) r (cells.map (·.address r)) := by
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
    refine ⟨Nat.le_add_right .., by simp [here], fun ok => cell.allowed_holds allows ok, fun ok => ?_,
      fun ok i a hi ha => ?_⟩
    · exact cell.allowed_holds allows (Bool.and_eq_true_iff.1 ok).2
    · simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨grid, apart⟩, -⟩ := ok
      simp only [Nat.add_sub_cancel_left] at hi
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨other, ho, rfl⟩ := ha
      obtain ⟨own, others, member, mine, its⟩ := isApart_holds apart (testBit_members.2 ⟨other, ho, rfl⟩)
      simp only [apartSets, List.mem_append, List.mem_map, List.mem_flatMap] at member
      rcases member with ⟨part, -, equal⟩ | ⟨cond, hc, member⟩
      · cases equal
        obtain ⟨_, found, mine⟩ := testBit_members.1 mine
        cases here.symm.trans found
        obtain ⟨_, found, its⟩ := testBit_members.1 its
        cases ho.symm.trans found
        have same := (beq_iff_eq.1 its).trans (beq_iff_eq.1 mine).symm
        exact ⟨grid_apart grid hi ho here same, grid_apart grid (Ne.symm hi) here ho same.symm⟩
      · split at member
        · rename_i p q
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
          rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals
            obtain ⟨_, found, mine⟩ := testBit_members.1 mine
            cases here.symm.trans found
            obtain ⟨_, found, its⟩ := testBit_members.1 its
            cases ho.symm.trans found
          · exact (Cell.apart_holds allows (allows _ hc) mine its).symm
          · exact Cell.apart_holds allows (allows _ hc) its mine
        · cases member

end Matchmark.Prove.Sat
