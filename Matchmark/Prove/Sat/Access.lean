/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Bytes
import Matchmark.Prove.Sat.Memory
import Matchmark.Prove.Sat.Place

/-!
# Instructions at one place

What one instruction does to the rows of a place: one that calculates, and a load or store of a cell.

A `lw` or `sw` needs no clauses. The address has to be the first value of a register plus a constant, and a cell
of the layout has to be there. Then a load only says that the register is in the row of the cell from now on, and
a store that the cell is in the row of the register. [`Lookup.lean`](Lookup.lean) has the loads and stores whose
address depends on the input.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- What `step` needs to do an instruction, with the registers in these rows. -/
def Paths.state (s : Paths) (row : Rows) : State where
  row := row
  next := s.next
  families := s.families
  known := s.known
  results := s.results
  sums := s.sums

/-- The same places and facts, with the rows, clauses and results of `t`. -/
def Paths.having (s : Paths) (t : State) : Paths where
  places := s.places
  next := t.next
  families := t.families
  known := t.known
  results := t.results
  sums := t.sums
  facts := s.facts

/--
The address of a load or store: the row that it starts from, and what it has more. If that row is one of the
first 32, the address is the first value of a register plus a constant.
-/
def Paths.address (s : Paths) (p : Place) (reg : Reg) (offset : Word) : Nat × Word :=
  match Total.origin s.sums (p.row reg.toNat) with
  | (base, plus) => (base, plus + offset)

/-- A `lw` of a cell of four bytes: `rd` is in the row of the cell. A shorter load needs cells of one byte. -/
def Paths.loadWord (s : Paths) (row : Rows) (op : Load) (rd : Reg) (slot : Slot) : Option (Rows × Paths) :=
  match op with
  | .word => ready (row slot.number) fun z => some (setRow row rd z, s)
  | _ => none

/--
Fills the highest `n` bits of `rd` with the bit below them. `slli` and `srai` by `n` do that, so code that has
these two instructions behind a load ends in the same row.
-/
def Paths.extend (s : Paths) (row : Rows) (rd : Reg) (n : Word) : Option (Rows × Paths) :=
  (Sat.step (s.state row) (.imm .sll rd rd n)).bind fun t =>
  (Sat.step t (.imm .sra rd rd n)).map fun t => (t.row, s.having t)

/-- `rd` gets what a load makes of the number in row `z`. -/
def Paths.loaded (s : Paths) (row : Rows) (op : Load) (rd : Reg) (z : Nat) : Option (Rows × Paths) :=
  match op with
  | .byte => s.extend (setRow row rd z) rd 24#32
  | .half => s.extend (setRow row rd z) rd 16#32
  | _ => some (setRow row rd z, s)

/-- A load from cells of one byte: `rd` is in a row that holds the number which they are together. -/
def Paths.loadBytes (s : Paths) (row : Rows) (op : Load) (rd : Reg) (slots : List Slot) : Option (Rows × Paths) :=
  readyList (slots.map fun slot => row slot.number) fun xs =>
    match s.join xs with
    | (z, s) => ready z fun z => s.loaded row op rd z

/-- A `sw` to a cell of four bytes: the cell is in the row of `rs2`. -/
def Paths.storeWord (s : Paths) (row : Rows) (op : Store) (rs2 : Reg) (slot : Slot) : Option (Rows × Paths) :=
  match op with
  | .word => ready (row rs2.toNat) fun z => some (Index.put row z slot.number, s)
  | _ => none

/-- Puts each of these rows into the place of its cell. -/
def putAll : List Slot → List Nat → Rows → Rows
  | slot :: slots, z :: zs, row => putAll slots zs (Index.put row z slot.number)
  | _, _, row => row

/-- A store to cells of one byte: each is in a row that holds one byte of `rs2`. -/
def Paths.storeBytes (s : Paths) (row : Rows) (rs2 : Reg) (slots : List Slot) : Option (Rows × Paths) :=
  bif slots.all fun slot => Nat.ble 1 slot.store then
    ready (row rs2.toNat) fun x =>
      match s.bytes x 0 slots.length with
      | (zs, s) => some (putAll slots zs row, bif slots.length.beq 4 then s.remember x zs else s)
  else none

/--
The rows behind a load or store at this place, and what is known then. `none` for every other instruction, and
if a cell is missing or the code may not use it.
-/
def Paths.access (s : Paths) (layout : Layout) (p : Place) : Instr → Option (Rows × Paths)
  | .load op rd rs1 offset =>
    match s.address p rs1 offset with
    | (base, plus) => (layout.find base plus).bind fun slot =>
      bif Nat.ble op.size slot.load then
        bif slot.cell.word then s.loadWord p.row op rd slot
        else (layout.bytes base plus op.size).bind (s.loadBytes p.row op rd)
      else none
  | .store op rs1 rs2 offset =>
    match s.address p rs1 offset with
    | (base, plus) => (layout.find base plus).bind fun slot =>
      bif Nat.ble op.size slot.store then
        bif slot.cell.word then s.storeWord p.row op rs2 slot
        else (layout.bytes base plus op.size).bind (s.storeBytes p.row rs2)
      else none
  | _ => none

/-! ## What is true for one input -/

variable {s : Paths} {p : Place} {vs : List Word} {course : Course} {here : Bool} {now : RV32.State}

/-- What `step` needs to know if the registers are in these rows. -/
theorem Paths.Sound.state (sound : s.Sound vs course) {row : Rows} {r : Regs}
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) {rows : Nat → Word} (hr : Starts vs rows) :
    (s.state row).Fits rows r :=
  ⟨fun i => regs i rows hr, sound.families rows hr, sound.known rows hr, sound.results rows hr,
    sound.sums rows hr⟩

/-- An instruction that calculates puts its numbers in new rows, no matter whether the run gets there. -/
theorem Paths.having_holds {t : State} {i : Instr} (sound : s.Sound vs course) {row : Rows} {r : Regs}
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) (h : Sat.step (s.state row) i = some t) :
    (s.having t).Sound (vs ++ newRows r i) course ∧
      ∀ rows, Starts (vs ++ newRows r i) rows → t.Fits rows (exec r i) := by
  have le : vs <+: vs ++ newRows r i := List.prefix_append ..
  have fits (rows : Nat → Word) (hr : Starts (vs ++ newRows r i) rows) :=
    step_fits h (sound.state regs (hr.of_prefix le)) fun j hj => by
      change rows (s.next + j) = _
      rw [sound.next]
      exact hr.behind hj
  refine ⟨⟨?_, fun rows hr => (fits rows hr).1.families, fun rows hr => (fits rows hr).1.known,
    fun rows hr => (fits rows hr).1.results, fun rows hr => (fits rows hr).1.sums,
    fun d hd => (sound.facts d hd).mono le, fun q hq => ?_⟩, fun rows hr => (fits rows hr).1⟩
  · have := (fits _ (starts_getD _)).2
    rw [List.length_append, ← sound.next]
    exact this
  · obtain ⟨b, now', h⟩ := sound.places q hq
    exact ⟨b, now', h.mono le⟩

/-- The rows behind an instruction that calculates hold the registers and the cells behind it. -/
theorem Paths.having_rows {t : State} {i : Instr} (sound : s.Sound vs course) {row : Rows}
    (rows : ∀ i < 32 + course.cells.length, Puts vs (row i) (held course.cells now i))
    (h : Sat.step (s.state row) i = some t) :
    (s.having t).Sound (vs ++ newRows now.regs i) course ∧ ∀ j < 32 + course.cells.length,
      Puts (vs ++ newRows now.regs i) (t.row j) (held course.cells ⟨exec now.regs i, now.mem⟩ j) := by
  have ⟨sound1, fits⟩ := having_holds sound
    (fun i => held_reg course.cells now i ▸ rows i.toNat (Nat.lt_add_right _ i.isLt)) h
  refine ⟨sound1, holds_rows (fun i rows hr => (fits rows hr).row i) fun i a n ha => ?_⟩
  simp only [step_behind h (Nat.le_add_right ..)]
  exact (held_cell now ha ▸ rows (32 + i) (Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 ha).1 32)).mono
    (List.prefix_append ..)

/-! ### Loads and stores -/

/--
What stays true from the start on: the first 32 rows hold what the registers held then, and what the layout says
about its cells is true. The cells are at these addresses and have these sizes.
-/
structure Began (layout : Layout) (parts : List Region) (cells : List (Word × Nat)) (start : RV32.State)
    (vs : List Word) : Prop where
  row : ∀ i : Reg, Puts vs i.toNat (read start.regs i)
  layout : layout.Holds parts start.regs cells

variable {code : List Encoded} {parts : List Region} {cells : List (Word × Nat)} {start : RV32.State}
  {layout : Layout}

theorem Began.mono {vs' : List Word} (h : Began layout parts cells start vs) (le : vs <+: vs') :
    Began layout parts cells start vs' := ⟨fun i => (h.row i).mono le, h.layout⟩

/-- A cell that is found is as far behind the address of the load or store as its offset says. -/
theorem Paths.address_holds {reg : Reg} {offset plus d : Word} {base : Nat} {cell : Cell}
    (sound : s.Sound vs course) (began : Began layout parts cells start vs)
    (hp : p.Holds vs course here now) (ha : s.address p reg offset = (base, plus))
    (hbase : cell.reg.toNat = base) (hplus : cell.offset = plus + d) :
    cell.address start.regs = read now.regs reg + offset + d := by
  have fits := sound.state hp.reg (starts_getD vs)
  have row : vs.getD (p.row reg.toNat) 0#32 = read now.regs reg := fits.row reg
  unfold Paths.address at ha
  split at ha
  rename_i plus' ho
  cases ha
  have first := began.row cell.reg _ (starts_getD vs)
  have zero : vs.getD 0 0#32 = 0#32 := (began.row 0#5 _ (starts_getD vs)).trans (read_x0 _)
  have sum : vs.getD (p.row reg.toNat) 0#32 = vs.getD base 0#32 + plus' := Total.origin_holds fits.sums zero ho
  rw [Cell.address, ← first, hbase, hplus, ← row, sum, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

/-- These are the cells of `n` single bytes from address `a` on. -/
structure Found (slots : List Slot) (parts : List Region) (r : Regs) (cells : List (Word × Nat)) (a : Word)
    (n : Nat) : Prop where
  length : slots.length = n
  holds : ∀ k slot, slots[k]? = some slot →
    slot.Holds parts r cells ∧ slot.cell.size = 1 ∧ slot.cell.address r = a + .ofNat 32 k

theorem Paths.bytes_found {reg : Reg} {offset plus : Word} {base n : Nat} {slots : List Slot}
    (sound : s.Sound vs course) (began : Began layout parts course.cells start vs) (hp : p.Holds vs course here now)
    (ha : s.address p reg offset = (base, plus)) (h : layout.bytes base plus n = some slots) :
    Found slots parts start.regs course.cells (read now.regs reg + offset) n := by
  obtain ⟨length, holds⟩ := began.layout.bytes h
  refine ⟨length, fun k slot hslot => ?_⟩
  obtain ⟨hs, size, hbase, hplus⟩ := holds k slot hslot
  exact ⟨hs, size, address_holds sound began hp ha hbase hplus⟩

/-- The shifts of `extend` fill a register as `lb` and `lh` do. -/
theorem read_extended (r : Regs) (rd : Reg) (v n : Word) (i : Reg) :
    read (exec (exec (write r rd v) (.imm .sll rd rd n)) (.imm .sra rd rd n)) i =
      read (write r rd (Op.eval .sra (Op.eval .sll v n) n)) i := by
  simp only [exec, RV32.read, RV32.write]
  by_cases zero : i = 0#5
  · simp only [zero, ite_true]
  · by_cases same : i = rd
    · subst same
      simp only [zero, ite_true, ite_false]
    · simp only [zero, same, ite_false]

theorem Paths.extend_holds {row row' : Rows} {r : Regs} {rd : Reg} {n : Word} {s' : Paths}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (h : s.extend row rd n = some (row', s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      (∀ i : Reg, Puts vs' (row' i.toNat) (read (exec (exec r (.imm .sll rd rd n)) (.imm .sra rd rd n)) i)) ∧
      ∀ k, 32 ≤ k → row' k = row k := by
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨sound1, fits1⟩ := having_holds sound regs ht
  obtain ⟨sound2, fits2⟩ := having_holds (s := s.having t) sound1 (row := t.row)
    (fun i rows hr => (fits1 rows hr).row i) hu
  exact ⟨_, (List.prefix_append ..).trans (List.prefix_append ..), sound2, rfl,
    fun i rows hr => (fits2 rows hr).row i, fun k hk => (step_behind hu hk).trans (step_behind ht hk)⟩

theorem Paths.loaded_holds {op : Load} {rd : Reg} {row row' : Rows} {r : Regs} {z : Nat} {v : Word} {s' : Paths}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i)) (hz : Puts vs z v)
    (h : s.loaded row op rd z = some (row', s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      (∀ i : Reg, Puts vs' (row' i.toNat) (read (write r rd (op.extend v)) i)) ∧
      ∀ k, 32 ≤ k → row' k = row k := by
  have regs (i : Reg) : Puts vs (setRow row rd z i.toNat) (read (write r rd v) i) :=
    fun rows hr => setRow_fits (fun i => regs i rows hr) (hz rows hr) i
  have behind (k : Nat) (hk : 32 ≤ k) : setRow row rd z k = row k := setRow_behind _ _ _ hk
  cases op with
  | byte =>
    obtain ⟨vs', le, sound', same, regs, others⟩ := extend_holds sound regs h
    exact ⟨vs', le, sound', same, fun i => signed_byte _ ▸ read_extended .. ▸ regs i,
      fun k hk => (others k hk).trans (behind k hk)⟩
  | half =>
    obtain ⟨vs', le, sound', same, regs, others⟩ := extend_holds sound regs h
    exact ⟨vs', le, sound', same, fun i => signed_half _ ▸ read_extended .. ▸ regs i,
      fun k hk => (others k hk).trans (behind k hk)⟩
  | byteUnsigned | halfUnsigned | word =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, regs, behind⟩

/-- The rows of these cells hold the bytes from address `a` on. -/
theorem Found.rows {a : Word} {n : Nat} {slots : List Slot} {row : Rows} {mem : Mem}
    (cell : ∀ i b m, course.cells[i]? = some (b, m) → Puts vs (row (32 + i)) (readMem mem b m))
    (found : Found slots parts start.regs course.cells a n) :
    HoldBytes vs (slots.map fun slot => row slot.number) mem a := by
  intro k x hx
  rw [List.getElem?_map] at hx
  obtain ⟨slot, hslot, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨hs, size, address⟩ := found.holds k slot hslot
  have cell := cell _ _ _ hs.address
  rwa [Nat.add_sub_cancel' hs.number, address, size, read_one] at cell

theorem Paths.loadBytes_holds {op : Load} {rd : Reg} {a : Word} {slots : List Slot} {row : Rows} {s' : Paths}
    (sound : s.Sound vs course) (hp : p.Holds vs course here now)
    (found : Found slots parts start.regs course.cells a op.size) (h : s.loadBytes p.row op rd slots = some (row, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      (∀ i : Reg, Puts vs' (row i.toNat)
        (read (write now.regs rd (op.extend (readMem now.mem a op.size))) i)) ∧
      ∀ k, 32 ≤ k → row k = p.row k := by
  have few : op.size ≤ 4 := by cases op <;> decide
  obtain ⟨vs1, le1, sound1, same1, hz⟩ :=
    join_holds sound (by rwa [List.length_map, found.length]) (found.rows fun _ _ _ => hp.cell)
  rw [List.length_map, found.length] at hz
  unfold Paths.loadBytes at h
  rw [readyList_eq] at h
  split at h
  rename_i z s1 joined
  rw [joined] at sound1 same1 hz
  rw [Sat.ready_eq] at h
  obtain ⟨vs2, le2, sound2, same2, regs, others⟩ := loaded_holds sound1 (fun i => (hp.reg i).mono le1) hz h
  exact ⟨vs2, le1.trans le2, sound2, same2.trans same1, regs, others⟩

/-- The row of a cell is the one that was put there, and the others stay. -/
theorem putAll_apply {slots : List Slot} {zs : List Nat} {row : Rows} {j : Nat} (long : slots.length = zs.length) :
    (∃ (k : Nat) (slot : Slot) (z : Nat),
        slots[k]? = some slot ∧ zs[k]? = some z ∧ slot.number = j ∧ putAll slots zs row j = z) ∨
      (∀ slot ∈ slots, j ≠ slot.number) ∧ putAll slots zs row j = row j := by
  induction slots generalizing zs row with
  | nil => exact .inr ⟨fun _ h => (nomatch h), by cases zs <;> rfl⟩
  | cons slot slots ih =>
    cases zs with
    | nil => cases long
    | cons z zs =>
      rcases ih (zs := zs) (row := Index.put row z slot.number) (Nat.succ.inj long) with
        ⟨k, slot', z', hslot, hz, number, same⟩ | ⟨others, same⟩
      · exact .inl ⟨k + 1, slot', z', hslot, hz, number, same⟩
      · by_cases here : j = slot.number
        · exact .inl ⟨0, slot, z, rfl, rfl, here.symm, same.trans (by rw [Rows.put_apply, ite_eq_left here])⟩
        · exact .inr ⟨fun other h => (List.mem_cons.1 h).elim (fun e => e ▸ here) (others other),
            same.trans (by rw [Rows.put_apply, ite_eq_right here])⟩

/-- These cells have all of the `n` bytes from address `a` on, and code may store there. -/
structure Covers (slots : List Slot) (parts : List Region) (r : Regs) (cells : List (Word × Nat)) (a : Word)
    (n : Nat) : Prop where
  holds : ∀ slot ∈ slots, slot.Holds parts r cells ∧ 0 < slot.store
  byte : ∀ k < n, ∃ slot ∈ slots, ∃ j < slot.cell.size, a + .ofNat 32 k = slot.cell.address r + .ofNat 32 j

theorem Found.covers {slots : List Slot} {r : Regs} {a : Word} {n : Nat} (found : Found slots parts r cells a n)
    (store : ∀ slot ∈ slots, 0 < slot.store) : Covers slots parts r cells a n := by
  refine ⟨fun slot hs => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
    exact ⟨(found.holds k slot hk).1, store slot hs⟩
  · have hslot := List.getElem?_eq_getElem (found.length.symm ▸ hk)
    obtain ⟨_, size, address⟩ := found.holds k _ hslot
    exact ⟨_, List.mem_of_getElem? hslot, 0, size ▸ Nat.one_pos, by rw [address, BitVec.add_zero]⟩

theorem Slot.Holds.covers {slot : Slot} {r : Regs} (hs : slot.Holds parts r cells) (store : 0 < slot.store) :
    Covers [slot] parts r cells (slot.cell.address r) slot.cell.size :=
  ⟨fun _ h => List.mem_singleton.1 h ▸ ⟨hs, store⟩, fun k hk => ⟨slot, .head _, k, hk, rfl⟩⟩

/-- A store there leaves all bytes behind the cells as they are. -/
theorem Covers.far {slots : List Slot} {r : Regs} {mem : Mem} {a x : Word} {n : Nat}
    (covers : Covers slots parts r cells a n) {address : Word}
    (far : ∀ cell ∈ cells, cell.2 ≤ (address - cell.1).toNat) : writeMem mem a x n address = mem address := by
  refine write_other _ _ _ _ n fun k hk => ?_
  obtain ⟨slot, member, j, hj, address⟩ := covers.byte k hk
  exact address ▸ ne_of_far (far _ (List.mem_of_getElem? (covers.holds slot member).1.address)) hj

/-- Where a store puts its number, and all other bytes. `zs` are the rows with what is in the cells behind it. -/
theorem putAll_holds {slots : List Slot} {zs : List Nat} {row : Rows} {r : Regs} {mem : Mem} {a x : Word} {n : Nat}
    (cell : ∀ i b m, cells[i]? = some (b, m) → Puts vs (row (32 + i)) (readMem mem b m))
    (covers : Covers slots parts r cells a n) (long : slots.length = zs.length)
    (new : ∀ (k : Nat) (slot : Slot) (z : Nat), slots[k]? = some slot → zs[k]? = some z →
      Puts vs z (readMem (writeMem mem a x n) (slot.cell.address r) slot.cell.size)) :
    (∀ i b m, cells[i]? = some (b, m) →
        Puts vs (putAll slots zs row (32 + i)) (readMem (writeMem mem a x n) b m)) ∧
      ∀ address, (∀ cell ∈ cells, cell.2 ≤ (address - cell.1).toNat) → writeMem mem a x n address = mem address := by
  refine ⟨fun i b m hi => ?_, fun _ => covers.far⟩
  · rcases putAll_apply (row := row) (j := 32 + i) long with ⟨k, slot, z, hslot, hz, number, same⟩ | ⟨others, same⟩
    · have at_cell := (covers.holds _ (List.mem_of_getElem? hslot)).1.address
      rw [number, Nat.add_sub_cancel_left, hi] at at_cell
      cases at_cell
      exact same ▸ new k slot z hslot hz
    · rw [same, read_same fun j hj => write_other _ _ _ _ n fun k hk => ?_]
      · exact cell i b m hi
      · obtain ⟨slot, member, j', hj', address⟩ := covers.byte k hk
        obtain ⟨hs, store⟩ := covers.holds slot member
        have ne : i ≠ slot.number - 32 := fun e => others slot member (by rw [e, Nat.add_sub_cancel' hs.number])
        have ⟨far, far'⟩ := hs.apart store i b m ne hi
        exact address ▸ ne_of_apart far' far hj hj'

/-- The registers are not among the cells that a store changes. -/
theorem putAll_reg {slots : List Slot} {zs : List Nat} {row : Rows} {r : Regs} {a : Word} {n : Nat}
    (covers : Covers slots parts r cells a n) (long : slots.length = zs.length) (i : Reg) :
    putAll slots zs row i.toNat = row i.toNat := by
  rcases putAll_apply (row := row) (j := i.toNat) long with ⟨k, slot, _, hslot, _, number, _⟩ | ⟨_, same⟩
  · exact absurd (number ▸ (covers.holds _ (List.mem_of_getElem? hslot)).1.number) (Nat.not_le.2 i.isLt)
  · exact same

/-- The bytes of a number, in the cells where a store puts them. -/
theorem Found.new {slots : List Slot} {zs : List Nat} {r : Regs} {mem : Mem} {a x : Word} {n : Nat}
    (found : Found slots parts r cells a n) (few : n ≤ 4)
    (bytes : ∀ j z, zs[j]? = some z → Puts vs z (byteOf x j)) (k : Nat) (slot : Slot) (z : Nat)
    (hslot : slots[k]? = some slot) (hz : zs[k]? = some z) :
    Puts vs z (readMem (writeMem mem a x n) (slot.cell.address r) slot.cell.size) := by
  obtain ⟨_, size, address⟩ := found.holds k slot hslot
  rw [size, address, read_one, write_byte _ _ _ few (found.length ▸ (List.getElem?_eq_some_iff.1 hslot).1)]
  exact bytes k z hz

theorem Paths.storeBytes_holds {rs2 : Reg} {a : Word} {n : Nat} {slots : List Slot} {row : Rows} {s' : Paths}
    (sound : s.Sound vs course) (hp : p.Holds vs course here now)
    (few : n ≤ 4) (found : Found slots parts start.regs course.cells a n)
    (h : s.storeBytes p.row rs2 slots = some (row, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      (∀ i : Reg, Puts vs' (row i.toNat) (read now.regs i)) ∧
      (∀ i b m, course.cells[i]? = some (b, m) →
        Puts vs' (row (32 + i)) (readMem (writeMem now.mem a (read now.regs rs2) n) b m)) ∧
      ∀ address, (∀ cell ∈ course.cells, cell.2 ≤ (address - cell.1).toNat) →
        writeMem now.mem a (read now.regs rs2) n address = now.mem address := by
  unfold Paths.storeBytes at h
  cases ok : slots.all fun slot => Nat.ble 1 slot.store with
  | false => rw [ok] at h; cases h
  | true =>
    rw [ok, Bool.cond_true, Sat.ready_eq] at h
    obtain ⟨vs1, le1, sound1, same1, long, bytes⟩ :=
      bytes_holds (k := 0) (n := slots.length) sound (by rwa [Nat.zero_add, found.length]) (hp.reg rs2)
    split at h
    rename_i zs s1 hzs
    rw [hzs] at sound1 same1 long bytes
    cases h
    have bytes (j z : Nat) (hz : zs[j]? = some z) : Puts vs1 z (byteOf (read now.regs rs2) j) :=
      Nat.zero_add j ▸ bytes j z hz
    have after : Paths.Sound (bif slots.length.beq 4 then s1.remember (p.row rs2.toNat) zs else s1) vs1
          course ∧
        (bif slots.length.beq 4 then s1.remember (p.row rs2.toNat) zs else s1).places = s1.places := by
      cases four : slots.length.beq 4 with
      | false => exact ⟨sound1, rfl⟩
      | true => exact remember_holds sound1 (long.trans (Nat.eq_of_beq_eq_true four)) ((hp.reg rs2).mono le1) bytes
    have covers := found.covers fun slot hs => Nat.le_of_ble_eq_true (List.all_eq_true.1 ok slot hs)
    exact ⟨vs1, le1, after.1, after.2.trans same1, fun i => (putAll_reg covers long.symm i).symm ▸ (hp.reg i).mono le1,
      putAll_holds (fun i b m hi => (hp.cell hi).mono le1) covers long.symm (found.new few bytes)⟩

/-- What the run does at a load or store, and the rows with its numbers behind it. -/
theorem Paths.access_holds {i : Instr} {row : Rows} {s' : Paths} (sound : s.Sound vs course)
    (began : Began layout parts course.cells start vs) (hp : p.Holds vs course here now)
    (hd : code[p.index]?.bind Encoded.decode = some i) (h : s.access layout p i = some (row, s')) :
    ∃ vs' now', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      RV32.step code parts p.index now = some (.at (p.index + 1) now') ∧
      (∀ address, (∀ cell ∈ course.cells, cell.2 ≤ (address - cell.1).toNat) → now'.mem address = now.mem address) ∧
      ∀ i < 32 + course.cells.length, Puts vs' (row i) (held course.cells now' i) := by
  unfold Paths.access at h
  split at h
  · rename_i op rd rs1 offset
    split at h
    rename_i base plus ha
    obtain ⟨slot, found, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hs, hbase, hplus⟩ := began.layout.find found
    have address := address_holds (d := 0#32) sound began hp ha hbase (by rw [hplus, BitVec.add_zero])
    rw [BitVec.add_zero] at address
    cases ok : Nat.ble op.size slot.load with
    | false => rw [ok] at h; cases h
    | true =>
      rw [ok, Bool.cond_true] at h
      have allowed := hs.load op.size (by cases op <;> decide) (Nat.le_of_ble_eq_true ok)
      rw [address] at allowed
      let now' : RV32.State :=
        ⟨write now.regs rd (op.extend (readMem now.mem (read now.regs rs1 + offset) op.size)), now.mem⟩
      have step : RV32.step code parts p.index now = some (.at (p.index + 1) now') := by
        simp [RV32.step, hd, allowed, now']
      cases word : slot.cell.word with
      | true =>
        rw [word, Bool.cond_true] at h
        unfold Paths.loadWord at h
        split at h
        · rw [Sat.ready_eq] at h
          cases h
          have cell := hp.cell hs.address
          rw [Nat.add_sub_cancel' hs.number, address, Cell.size, word, Bool.cond_true] at cell
          refine ⟨vs, now', List.prefix_rfl, sound, rfl, step, fun _ _ => rfl,
            holds_rows (fun i rows hr => setRow_fits (fun i => hp.reg i rows hr) (cell rows hr) i)
              fun i a n ha => ?_⟩
          simp only [setRow_behind _ _ _ (Nat.le_add_right ..)]
          exact hp.cell ha
        · cases h
      | false =>
        rw [word, Bool.cond_false] at h
        obtain ⟨slots, hslots, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨vs', le, sound', same, regs, others⟩ :=
          loadBytes_holds sound hp (bytes_found sound began hp ha hslots) h
        refine ⟨vs', now', le, sound', same, step, fun _ _ => rfl, holds_rows regs fun i a n ha => ?_⟩
        rw [others _ (Nat.le_add_right ..)]
        exact (hp.cell ha).mono le
  · rename_i op rs1 rs2 offset
    split at h
    rename_i base plus ha
    obtain ⟨slot, found, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hs, hbase, hplus⟩ := began.layout.find found
    have address := address_holds (d := 0#32) sound began hp ha hbase (by rw [hplus, BitVec.add_zero])
    rw [BitVec.add_zero] at address
    cases ok : Nat.ble op.size slot.store with
    | false => rw [ok] at h; cases h
    | true =>
      rw [ok, Bool.cond_true] at h
      have enough := Nat.le_of_ble_eq_true ok
      have allowed := hs.store op.size (by cases op <;> decide) enough
      rw [address] at allowed
      let now' : RV32.State :=
        ⟨now.regs, writeMem now.mem (read now.regs rs1 + offset) (read now.regs rs2) op.size⟩
      have step : RV32.step code parts p.index now = some (.at (p.index + 1) now') := by
        simp [RV32.step, hd, allowed, now']
      cases word : slot.cell.word with
      | true =>
        rw [word, Bool.cond_true] at h
        unfold Paths.storeWord at h
        split at h
        · rw [Sat.ready_eq] at h
          cases h
          have covers := hs.covers (Nat.lt_of_lt_of_le (by decide) enough)
          have size : slot.cell.size = 4 := by rw [Cell.size, word, Bool.cond_true]
          rw [address, size] at covers
          have ⟨cell, far⟩ := putAll_holds (x := read now.regs rs2) (zs := [p.row rs2.toNat])
            (fun _ _ _ => hp.cell) covers rfl fun
              | 0, _, _, rfl, rfl => by rw [address, size, read_write_four]; exact hp.reg rs2
          exact ⟨vs, now', List.prefix_rfl, sound, rfl, step, far,
            holds_rows (fun i => (putAll_reg (zs := [p.row rs2.toNat]) covers rfl i).symm ▸ hp.reg i) cell⟩
        · cases h
      | false =>
        rw [word, Bool.cond_false] at h
        obtain ⟨slots, hslots, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨vs', le, sound', same, regs, rest, far⟩ :=
          storeBytes_holds sound hp (by cases op <;> decide) (bytes_found sound began hp ha hslots) h
        exact ⟨vs', now', le, sound', same, step, far, holds_rows regs rest⟩
  · cases h

end Matchmark.Prove.Sat
