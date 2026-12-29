/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Access

/-!
# One side of a claim with calls

Between two calls each side is straight code. A `Half` says in which rows the registers of one side are, and the
bytes of memory that are known. A byte is named by a key: the register that its address was counted from when the
compared function was called, and how far behind it the byte is. So the stack pointer of a side stays a row like any
other, and nothing is said to the solver about addresses.

The lemmas here speak about any registers `r` and any bytes `val` for the keys. The numbers of a run are one example.
Any other numbers that fit the rows are one too, and that shows that the rows of a call can always be filled.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The course of a run whose places nobody needs. -/
def anywhere : Course := ⟨[], fun _ _ => False⟩

/-- The byte that is `offset` behind the first value of register `reg`. -/
def keyOf (reg : Nat) (offset : Word) : Nat := reg * 4294967296 + offset.toNat

/-- The address of the byte, when the registers held `r` at the start. -/
def keyAddress (r : Regs) (k : Nat) : Word := read r (.ofNat 5 (k / 4294967296)) + .ofNat 32 k

structure Half where
  /-- the first value of a register that can differ on the two sides is this many rows behind its number -/
  shift : Nat
  /-- the row of each register -/
  row : Rows
  /-- keys and the row of the byte. With `none`, a store has perhaps changed the byte, and nothing is known about it. -/
  cells : List (Nat × Option Nat)

/-- The row of this byte, if there is one. -/
def Half.cell (h : Half) (k : Nat) : Option Nat := (h.cells.find? fun c => c.1.beq k).bind (·.2)

/-- A new row for a number, about which nothing is known. -/
def Paths.unknown (s : Paths) : Nat × Paths := (s.next, { s with next := s.next + 1 })

/-- A new row for a byte. -/
def Paths.unknownByte (s : Paths) : Nat × Paths :=
  (s.next, { s with
    next := s.next + 1
    known := .within s.next 255#32 :: s.known
    facts := s.facts.add (.byte s.next 0 s.next) s.next })

/-- Rows with these bytes. A byte without a row gets a new one. -/
def Half.rowsOf (h : Half) : List Nat → Paths → List Nat × Paths
  | [], s => ([], s)
  | k :: ks, s =>
    match h.cell k with
    | some z => match h.rowsOf ks s with | (zs, s) => (z :: zs, s)
    | none => match s.unknownByte with
      | (z, s) => match h.rowsOf ks s with | (zs, s) => (z :: zs, s)

/-- A load of these bytes into `rd`. -/
def Half.load (h : Half) (s : Paths) (op : Load) (rd : Reg) (keys : List Nat) : Option (Half × Paths) :=
  match h.rowsOf keys s with
  | (xs, s) => readyList xs fun xs =>
    match s.join xs with
    | (z, s) => ready z fun z => (s.loaded h.row op rd z).map fun (row, s) => ({ h with row }, s)

/-- These bytes are in these rows from now on. -/
def putCells : List Nat → List Nat → List (Nat × Option Nat) → List (Nat × Option Nat)
  | k :: ks, z :: zs, cells => (k, some z) :: (putCells ks zs cells).filter fun c => !c.1.beq k
  | _, _, cells => cells

/-- A store of `rs2` to these bytes. -/
def Half.store (h : Half) (s : Paths) (rs2 : Reg) (keys : List Nat) : Half × Paths :=
  ready (h.row rs2.toNat) fun x =>
    match s.bytes x 0 keys.length with
    | (zs, s) => ({ h with cells := putCells keys zs h.cells }, bif keys.length.beq 4 then s.remember x zs else s)

/-! ## What the rows hold -/

/-- The registers hold `r`, and the bytes with a row are those that `val` has for their keys. -/
structure Half.Holds (h : Half) (vs : List Word) (r : Regs) (val : Nat → BitVec 8) : Prop where
  reg : ∀ i : Reg, Puts vs (h.row i.toNat) (read r i)
  cell : ∀ k z, (k, some z) ∈ h.cells → Puts vs z ((val k).setWidth 32)

/-- The number whose bytes have these keys, the lowest one first. -/
def valueOf (val : Nat → BitVec 8) (keys : List Nat) : Word :=
  readMem (fun a => val (keys.getD a.toNat 0)) 0#32 keys.length

variable {s s' : Paths} {h h' : Half} {vs vs' : List Word} {r : Regs} {val val' : Nat → BitVec 8}

theorem Half.Holds.mono (holds : h.Holds vs r val) (le : vs <+: vs') : h.Holds vs' r val :=
  ⟨fun i => (holds.reg i).mono le, fun k z hz => (holds.cell k z hz).mono le⟩

theorem keyAddress_keyOf (r : Regs) (i : Reg) (offset : Word) :
    keyAddress r (keyOf i.toNat offset) = read r i + offset := by
  have quotient : keyOf i.toNat offset / 4294967296 = i.toNat := by
    have := offset.isLt
    unfold keyOf; omega
  have rest : BitVec.ofNat 32 (keyOf i.toNat offset) = offset := by
    refine BitVec.eq_of_toNat_eq ?_
    have := offset.isLt
    rw [BitVec.toNat_ofNat]; unfold keyOf; omega
  rw [keyAddress, quotient, rest, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Half.cell_mem {k z : Nat} (hz : h.cell k = some z) : (k, some z) ∈ h.cells := by
  obtain ⟨⟨k', c⟩, found, rfl⟩ := Option.bind_eq_some_iff.1 hz
  have same : k' = k := Nat.eq_of_beq_eq_true (List.find?_some (p := fun c : Nat × Option Nat => c.1.beq k) found)
  exact same ▸ List.mem_of_find?_eq_some found

/-- A row is added that holds `v`. -/
theorem Paths.unknown_holds (sound : s.Sound vs anywhere) (v : Word) :
    ∃ vs', vs <+: vs' ∧ s.unknown.2.Sound vs' anywhere ∧ Puts vs' s.unknown.1 v :=
  ⟨vs ++ [v], List.prefix_append .., sound.add (more := [v]) (fs := []) (facts := s.facts)
    (fun _ _ _ hf => nomatch hf) fun _ => .inr,
    fun rows hr => (congrArg rows sound.next).trans (hr.behind (j := 0) (by simp))⟩

theorem byteOf_setWidth (b : BitVec 8) : byteOf (b.setWidth 32) 0 = b.setWidth 32 := by
  have := byteOf_read (fun _ => b) 0#32 (n := 1) (k := 0) (by decide) (by decide)
  rwa [read_one] at this

/-- A row is added that holds the byte `b`. -/
theorem Paths.unknownByte_holds (sound : s.Sound vs anywhere) (b : BitVec 8) :
    ∃ vs', vs <+: vs' ∧ s.unknownByte.2.Sound vs' anywhere ∧ Puts vs' s.unknownByte.1 (b.setWidth 32) := by
  have hz : Puts (vs ++ [b.setWidth 32]) s.next (b.setWidth 32) :=
    fun rows hr => (congrArg rows sound.next).trans (hr.behind (j := 0) (by simp))
  refine ⟨_, List.prefix_append .., sound.more (more := [b.setWidth 32]) (fs := []) (ks := [_])
    (fun _ _ _ hf => nomatch hf) (fun rows hr f hf => ?_)
    (fun rows hr => sound.sums rows (hr.of_prefix (List.prefix_append ..))) fun d hd => ?_, hz⟩
  · cases List.mem_singleton.1 hf
    refine Known.within_holds fun i hi => ?_
    rw [hz rows hr, ← byteOf_setWidth] at hi
    exact (Bool.and_eq_true_iff.1 ((BitVec.getLsbD_and ..).symm.trans hi)).2
  · refine (Index.mem_add hd).imp_left ?_
    rintro rfl
    exact ⟨_, hz, (byteOf_setWidth b).symm ▸ hz⟩

/-! ### Loads and stores -/

theorem Half.rowsOf_holds (holds : h.Holds vs r val) (sound : s.Sound vs anywhere) (keys : List Nat) :
    ∃ vs', vs <+: vs' ∧ (h.rowsOf keys s).2.Sound vs' anywhere ∧ (h.rowsOf keys s).1.length = keys.length ∧
      ∀ (j k z : Nat), keys[j]? = some k → (h.rowsOf keys s).1[j]? = some z → Puts vs' z ((val k).setWidth 32) := by
  induction keys generalizing s vs with
  | nil => exact ⟨vs, List.prefix_rfl, sound, rfl, fun _ _ _ hk => nomatch hk⟩
  | cons k ks ih =>
    unfold Half.rowsOf
    split
    · rename_i z hz
      obtain ⟨vs', le, sound', length, rows⟩ := ih holds sound
      refine ⟨vs', le, sound', congrArg (· + 1) length, fun j k' z' hk hz' => ?_⟩
      cases j with
      | zero => cases hk; cases hz'; exact (holds.cell k z (cell_mem hz)).mono le
      | succ j => exact rows j k' z' hk hz'
    · obtain ⟨vs1, le1, sound1, hz⟩ := Paths.unknownByte_holds sound (val k)
      obtain ⟨vs', le, sound', length, rows⟩ := ih (holds.mono le1) sound1
      refine ⟨vs', le1.trans le, sound', congrArg (· + 1) length, fun j k' z' hk hz' => ?_⟩
      cases j with
      | zero => cases hk; cases hz'; exact hz.mono le
      | succ j => exact rows j k' z' hk hz'

theorem Half.load_holds {op : Load} {rd : Reg} {keys : List Nat} (holds : h.Holds vs r val)
    (sound : s.Sound vs anywhere) (few : keys.length ≤ 4) (run : h.load s op rd keys = some (h', s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere ∧ h'.shift = h.shift ∧ h'.cells = h.cells ∧
      h'.Holds vs' (write r rd (op.extend (valueOf val keys))) val := by
  obtain ⟨vs1, le1, sound1, length, rows⟩ := rowsOf_holds holds sound keys
  unfold Half.load at run
  split at run
  rename_i xs s1 hx
  rw [hx] at sound1 length rows
  rw [readyList_eq] at run
  have bytes : HoldBytes vs1 xs (fun a => val (keys.getD a.toNat 0)) 0#32 := by
    intro k x hk
    have hlt : k < keys.length := length ▸ (List.getElem?_eq_some_iff.1 hk).1
    have small : (0#32 + BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    have := rows k _ x (List.getElem?_eq_getElem hlt) hk
    simpa only [small, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some] using this
  obtain ⟨vs2, le2, sound2, _, hz⟩ := Paths.join_holds sound1 (length ▸ few) bytes
  split at run
  rename_i z s2 joined
  rw [joined] at sound2 hz
  rw [Sat.ready_eq] at run
  obtain ⟨⟨row, s3⟩, loaded, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  rw [show xs.length = keys.length from length] at hz
  obtain ⟨vs3, le3, sound3, _, regs, _⟩ :=
    Paths.loaded_holds sound2 (fun i => (holds.reg i).mono (le1.trans le2)) hz loaded
  exact ⟨vs3, (le1.trans le2).trans le3, sound3, rfl, rfl, regs,
    fun k z hz => (holds.cell k z hz).mono ((le1.trans le2).trans le3)⟩

theorem putCells_mem {ks zs : List Nat} {cells : List (Nat × Option Nat)} (long : zs.length = ks.length)
    {k : Nat} {z : Option Nat} (mem : (k, z) ∈ putCells ks zs cells) :
    (∃ (j z' : Nat), ks[j]? = some k ∧ zs[j]? = some z' ∧ z = some z') ∨ (k ∉ ks ∧ (k, z) ∈ cells) := by
  induction ks generalizing zs with
  | nil => exact .inr ⟨List.not_mem_nil, by cases zs <;> exact mem⟩
  | cons k1 ks ih =>
    cases zs with
    | nil => cases long
    | cons z1 zs =>
      rcases List.mem_cons.1 mem with same | mem
      · cases same
        exact .inl ⟨0, z1, rfl, rfl, rfl⟩
      · obtain ⟨mem, ne⟩ := List.mem_filter.1 mem
        rcases ih (Nat.succ.inj long) mem with ⟨j, z', hk, hz, same⟩ | ⟨not, mem⟩
        · exact .inl ⟨j + 1, z', hk, hz, same⟩
        · refine .inr ⟨fun h => ?_, mem⟩
          rcases List.mem_cons.1 h with rfl | h
          · simp at ne
          · exact not h

theorem beq_false {a b : Nat} (h : a ≠ b) : a.beq b = false :=
  Bool.eq_false_iff.2 fun same => h (Nat.eq_of_beq_eq_true same)

theorem putCells_new {ks zs : List Nat} {cells : List (Nat × Option Nat)} (long : zs.length = ks.length) {k : Nat}
    (mem : k ∈ ks) : ∃ z, (k, some z) ∈ putCells ks zs cells := by
  induction ks generalizing zs with
  | nil => cases mem
  | cons k1 ks ih =>
    cases zs with
    | nil => cases long
    | cons z1 zs =>
      by_cases same : k = k1
      · exact ⟨z1, same ▸ .head _⟩
      · obtain ⟨z, hz⟩ := ih (Nat.succ.inj long) ((List.mem_cons.1 mem).resolve_left same)
        exact ⟨z, .tail _ (List.mem_filter.2 ⟨hz, by rw [beq_false same]; rfl⟩)⟩

theorem putCells_old {ks zs : List Nat} {cells : List (Nat × Option Nat)} {c : Nat × Option Nat} (mem : c ∈ cells)
    (not : c.1 ∉ ks) : c ∈ putCells ks zs cells := by
  induction ks generalizing zs with
  | nil => cases zs <;> exact mem
  | cons k1 ks ih =>
    cases zs with
    | nil => exact mem
    | cons z1 zs =>
      have ne : c.1 ≠ k1 := fun same => not (same ▸ .head _)
      exact .tail _ (List.mem_filter.2 ⟨ih fun h => not (.tail _ h), by rw [beq_false ne]; rfl⟩)

/-- Behind a store the bytes with these keys are those of the register, and `val'` has the others as before. -/
theorem Half.store_holds {rs2 : Reg} {keys : List Nat} (holds : h.Holds vs r val) (sound : s.Sound vs anywhere)
    (few : keys.length ≤ 4)
    (new : ∀ (j k : Nat), keys[j]? = some k → (val' k).setWidth 32 = byteOf (read r rs2) j)
    (old : ∀ k z, (k, some z) ∈ h.cells → k ∉ keys → val' k = val k) :
    ∃ vs', vs <+: vs' ∧ (h.store s rs2 keys).2.Sound vs' anywhere ∧ (h.store s rs2 keys).1.shift = h.shift ∧
      (∃ zs : List Nat, zs.length = keys.length ∧ (h.store s rs2 keys).1.cells = putCells keys zs h.cells) ∧
      (h.store s rs2 keys).1.Holds vs' r val' := by
  obtain ⟨vs', le, sound', _, long, rows⟩ :=
    Paths.bytes_holds (k := 0) (n := keys.length) sound (by omega) (holds.reg rs2)
  unfold Half.store
  rw [Sat.ready_eq]
  split
  rename_i zs s1 hzs
  rw [hzs] at sound' long rows
  simp only at long
  simp only [Nat.zero_add] at rows
  refine ⟨vs', le, ?_, rfl, ⟨zs, long, rfl⟩, fun i => (holds.reg i).mono le, fun k z mem => ?_⟩
  · cases four : keys.length.beq 4 with
    | false => exact sound'
    | true => exact (Paths.remember_holds sound' (long.trans (Nat.eq_of_beq_eq_true four))
        ((holds.reg rs2).mono le) rows).1
  · rcases putCells_mem long mem with ⟨j, z', hk, hz, same⟩ | ⟨not, mem⟩
    · cases same
      exact new j k hk ▸ rows j z hz
    · exact old k z mem not ▸ (holds.cell k z mem).mono le

/-! ### Instructions that calculate -/

/-- An instruction that calculates. -/
def Half.calculate (h : Half) (s : Paths) (i : Instr) : Option (Half × Paths) :=
  (Sat.step (s.state h.row) i).map fun t => ({ h with row := t.row }, s.having t)

theorem Half.calculate_holds {i : Instr} (holds : h.Holds vs r val) (sound : s.Sound vs anywhere)
    (run : h.calculate s i = some (h', s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere ∧ h'.shift = h.shift ∧ h'.cells = h.cells ∧
      h'.Holds vs' (exec r i) val := by
  obtain ⟨t, ht, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  obtain ⟨sound', fits⟩ := Paths.having_holds sound holds.reg ht
  exact ⟨_, List.prefix_append .., sound', rfl, rfl, fun i rows hr => (fits rows hr).row i,
    fun k z hz => (holds.cell k z hz).mono (List.prefix_append ..)⟩

end Matchmark.Prove.Sat
