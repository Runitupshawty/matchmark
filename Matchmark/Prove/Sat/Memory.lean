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
without the solver: they have to have the same register, and then the constants decide.

What a cell may be used for follows from the claim alone:

- A load needs the cell inside one of the claim's parts, and a condition by which its address is a multiple
  of four.
- A store needs a part that may be written as well, and that no two cells have a byte in common.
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

/-- None of the four bytes is in the part. -/
def Cell.outside (cell : Cell) (assume : List Cond) (part : Part) : Bool :=
  let first := Cell.of assume part.reg part.offset
  part.size == 0 || (first.reg == cell.reg && decide (4 ≤ (first.offset - cell.offset).toNat) &&
    decide (part.size ≤ (cell.offset - first.offset).toNat))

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

/-- The cells count from one register, each begins at a multiple of four from there, and they are in order. -/
def grid : List Cell → Bool
  | [] => true
  | [a] => a.offset.toNat % 4 == 0
  | a :: b :: rest => a.offset.toNat % 4 == 0 && a.reg == b.reg &&
      decide (a.offset.toNat < b.offset.toNat) && grid (b :: rest)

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
  let apart := grid cells
  { width := 32 + cells.length
    slots := cells.zipIdx.foldl (fun t (cell, j) =>
      t.add ⟨cell, 32 + j, cell.allowed c false, apart && cell.allowed c true⟩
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

theorem Cell.outside_holds {cell : Cell} {part : Part} (h : ∀ cond ∈ assume, cond.Holds r)
    (outside : cell.outside assume part = true) {address : Word}
    (here : (address - cell.address r).toNat < 4) : ¬ (part.region r).Has address 1 := by
  have first := Cell.of_address h part.reg part.offset
  simp only [Cell.outside, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at outside
  rcases outside with none | ⟨⟨same, before⟩, behind⟩
  · simp only [Region.Has, Part.region]
    omega
  · simp only [Region.Has, Part.region, ← first, Cell.address, same] at here ⊢
    rw [sub_split _ (read r cell.reg + cell.offset), add_sub_add, toNat_near_add here before]
    exact Nat.not_le.2 (Nat.lt_succ_of_le (Nat.le_trans behind (Nat.le_add_left ..)))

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
  refine ⟨⟨part, hp, ?_⟩, fun part hp has => ?_⟩
  · have := inside_holds h inside
    simp only [Region.Has] at this ⊢
    rw [sub_split _ (cell.address r), BitVec.toNat_add]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.mod_le ..)) (by omega)
  · exact (others part hp).resolve_right fun outside => outside_holds h outside here has

/-- Two cells on one grid have no byte in common. -/
theorem grid_apart {cells : List Cell} (h : grid cells = true) {i j : Nat} {a b : Cell} (hij : i ≠ j)
    (ha : cells[i]? = some a) (hb : cells[j]? = some b) :
    4 ≤ (a.address r - b.address r).toNat := by
  have order : ∀ (cells : List Cell), grid cells = true → ∀ a ∈ cells, a.offset.toNat % 4 = 0 ∧
      ∀ first ∈ cells.head?, a.reg = first.reg ∧ first.offset.toNat ≤ a.offset.toNat := by
    intro cells
    induction cells with
    | nil => simp
    | cons first rest ih =>
      intro h a ha
      cases rest with
      | nil =>
        cases List.mem_singleton.1 ha
        simpa [grid] using h
      | cons second rest =>
        simp only [grid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨four, same⟩, less⟩, h⟩ := h
        rcases List.mem_cons.1 ha with rfl | ha
        · simp [four]
        · obtain ⟨four', next⟩ := ih h a ha
          obtain ⟨same', less'⟩ := next second rfl
          refine ⟨four', fun f hf => ?_⟩
          cases Option.some.inj hf
          exact ⟨same'.trans same.symm, by omega⟩
  have less : ∀ (cells : List Cell), grid cells = true → ∀ (i j : Nat) (a b : Cell), i < j →
      cells[i]? = some a → cells[j]? = some b → a.offset.toNat < b.offset.toNat := by
    intro cells
    induction cells with
    | nil => simp
    | cons first rest ih =>
      intro h i j a b hij ha hb
      cases rest with
      | nil =>
        cases j with
        | zero => omega
        | succ j => simp at hb
      | cons second rest =>
        simp only [grid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨four, same⟩, less⟩, h⟩ := h
        cases j with
        | zero => omega
        | succ j =>
          rw [List.getElem?_cons_succ] at hb
          cases i with
          | zero =>
            cases Option.some.inj ha
            have := (order _ h b (List.mem_of_getElem? hb)).2 second rfl
            omega
          | succ i => exact ih h i j a b (by omega) (by simpa using ha) hb
  have ma := order cells h a (List.mem_of_getElem? ha)
  have mb := order cells h b (List.mem_of_getElem? hb)
  have same : a.reg = b.reg := by
    cases cells with
    | nil => simp at ha
    | cons first rest => exact (ma.2 first rfl).1.trans (mb.2 first rfl).1.symm
  have differ : a.offset.toNat ≠ b.offset.toNat := by
    rcases Nat.lt_or_gt_of_ne hij with hij | hij
    · exact Nat.ne_of_lt (less cells h i j a b hij ha hb)
    · exact Nat.ne_of_gt (less cells h j i b a hij hb ha)
  rw [Cell.address, Cell.address, same, add_sub_add]
  exact four_apart ma.1 mb.1 fun h => differ (congrArg BitVec.toNat h)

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
    · have apart := (Bool.and_eq_true_iff.1 ok).1
      simp only [Nat.add_sub_cancel_left] at hi
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨other, ho, rfl⟩ := ha
      exact ⟨grid_apart apart hi ho here, grid_apart apart (Ne.symm hi) here ho⟩

end Matchmark.Prove.Sat
