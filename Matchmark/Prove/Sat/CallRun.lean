/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls
import Matchmark.Prove.CallCheck
import Matchmark.Prove.Sat.Half
import Matchmark.Prove.Sat.Paths

/-!
# From one call to the next

`run` follows the straight code of one side with rows for its numbers, up to the next call of a function that is only
named, or to its end.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-- Whether this register holds the same on both sides when the function is called. -/
def shared (f : Function) (i : Nat) : Bool :=
  i.beq 0 || i.beq 3 || i.beq 4 || (f.args ++ f.mayRead).any fun reg => reg.toNat.beq i

/-- The row with the first value of register `i`, on the side whose own rows begin at `shift`. -/
def startRow (f : Function) (shift i : Nat) : Nat := bif shared f i then i else shift + i

/--
The key of the byte at this register plus `offset`. The address has to be the first value of a register plus a
constant.
-/
def Half.key (h : Half) (f : Function) (s : Paths) (reg : Reg) (offset : Word) : Option Nat :=
  (Total.ofRow s.sums (h.row reg.toNat)).bind fun t => (Total.alone 12 t).bind fun y =>
    ready (y % 32) fun i => bif (startRow f h.shift i).beq y then some (keyOf i (.ofNat 32 t + offset)) else none

/-- Whether these `n` bytes are in the highest `stack` bytes below the first value of the stack pointer. -/
def inFrame (stack k n : Nat) : Bool :=
  (k / 4294967296).beq 2 && (4294967296 - stack).ble (k % 4294967296) && (k % 4294967296 + n).ble 4294967296

/-- The keys of `n` bytes that follow each other. -/
def keysFrom (k n : Nat) : List Nat := (List.range n).map (k + ·)

/-- The two sides, the one that runs and the one that waits. -/
structure Two where
  own : Half
  other : Half
  rows : Paths

/-- Gets ready for a load or store of `n` bytes. It is `none` if the code may perhaps not do that. -/
def Two.reach (f : Function) (t : Two) (k n : Nat) : Option Two :=
  bif inFrame f.stack k n && (k % n).beq 0 then some t else none

/-- One instruction that neither jumps nor returns. -/
def Two.exec (f : Function) (t : Two) : Instr → Option Two
  | .load op rd rs1 offset =>
    (t.own.key f t.rows rs1 offset).bind fun k => ready k fun k => (t.reach f k op.size).bind fun t =>
      (t.own.load t.rows op rd (keysFrom k op.size)).map fun (own, rows) => { t with own, rows }
  | .store op rs1 rs2 offset =>
    (t.own.key f t.rows rs1 offset).bind fun k => ready k fun k => (t.reach f k op.size).map fun t =>
      match t.own.store t.rows rs2 (keysFrom k op.size) with
      | (own, rows) => { t with own, rows }
  | .branch .. | .jump .. | .ret => none
  | i => (t.own.calculate t.rows i).map fun (own, rows) => { t with own, rows }

/-- Where a side is, as far as the code says it. At the end this is the row of the number in `ra`. -/
inductive Where
  | at (pc : Word) (back : List Word)
  | call (g : Function) (back : List Word)
  | exit (z : Nat)

/-- A point that the run gets to by a jump. -/
def Where.goTo (named : List (Word × Function)) (pc : Word) (back : List Word) : Where :=
  match named.find? (·.1 = pc) with
  | some (_, g) => .call g back
  | none => .at pc back

/-- The point behind a return, with this row for `ra`. -/
def Where.comeBack (named : List (Word × Function)) (s : Paths) (ra : Nat) : List Word → Option Where
  | [] => some (.exit ra)
  | latest :: rest => (s.constant ra).bind fun v =>
    if v &&& 0xfffffffe#32 = latest then some (.goTo named latest rest) else none

/-- One instruction at this address, and where the run is then. -/
def Two.next (f : Function) (code : List Piece) (named : List (Word × Function)) (t : Two) (pc : Word)
    (back : List Word) : Option (Where × Two) :=
  (fetch code pc).bind fun i =>
    let after := pc + .ofNat 32 i.size
    match callOffset i, i.decode with
    | some offset, _ =>
      match t.rows.number after with
      | (z, rows) => ready z fun z =>
        some (.goTo named (pc + offset) (after :: back),
          { t with own := { t.own with row := setRow t.own.row 1#5 z }, rows })
    | none, some (.jump offset) => some (.goTo named (pc + offset) back, t)
    | none, some .ret => ready (t.own.row 1) fun ra => (Where.comeBack named t.rows ra back).map (·, t)
    | none, some i => (t.exec f i).map (.goTo named after back, ·)
    | none, none => none

/-- `go pc`, with the number worked out first. -/
def readyWord {α : Type} (pc : Word) (go : Word → α) : α := ready pc.toNat fun n => go (.ofNat 32 n)

theorem readyWord_eq {α : Type} (pc : Word) (go : Word → α) : readyWord pc go = go pc := by
  rw [readyWord, Sat.ready_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Follows one side up to the next call or to the end, for at most so many instructions. -/
def Two.run (f : Function) (code : List Piece) (named : List (Word × Function)) :
    Nat → Where → Two → Option (Where × Two)
  | 0, _, _ => none
  | n + 1, .at pc back, t =>
    readyWord pc fun pc => t.rows.ready fun rows =>
      (Two.next f code named { t with rows } pc back).bind fun (w, t) => run f code named n w t
  | _, w, t => some (w, t)

/-! ## What is true of a run -/

/-- The point of a run that this describes. -/
inductive Where.Stands (vs : List Word) (s : RV32.State) : Where → Point → Prop
  | at {pc : Word} {back : List Word} : Where.Stands vs s (.at pc back) (.at pc back s)
  | call {g : Function} {back : List Word} : Where.Stands vs s (.call g back) (.call g back s)
  | exit {z : Nat} {v : Word} (hz : Puts vs z v) :
      Where.Stands vs s (.exit z) (.exit ⟨v &&& 0xfffffffe#32, s.regs, s.mem⟩)

/-- The bytes of memory, by their keys. -/
def bytesOf (r : Regs) (m : Mem) (k : Nat) : BitVec 8 := m (keyAddress r k)

/-- No row holds the byte at this address. -/
def Half.Free (h : Half) (r : Regs) (a : Word) : Prop := ∀ k z, (k, some z) ∈ h.cells → a ≠ keyAddress r k

/-- What is true of one side between two calls. It began in `s₀`, on the stack `S`. -/
structure Half.At (f : Function) (S : Stack) (s₀ : RV32.State) (vs : List Word) (h : Half) (now : RV32.State) :
    Prop where
  holds : h.Holds vs now.regs (bytesOf s₀.regs now.mem)
  start : ∀ i : Reg, Puts vs (startRow f h.shift i.toNat) (read s₀.regs i)
  keys : ∀ k z, (k, some z) ∈ h.cells → inFrame f.stack k 1 = true

/-- What is true of both sides. The one that runs is in the state `now`, and the other one in the state `wait`. -/
structure Two.Holds (f : Function) (S T : Stack) (s₀ t₀ : RV32.State) (vs : List Word) (t : Two)
    (now wait : RV32.State) :
    Prop where
  rows : t.rows.Sound vs anywhere
  own : t.own.At f S s₀ vs now
  other : t.other.At f T t₀ vs wait
  /-- memory outside of the stacks is the same, apart from the bytes in rows of their own -/
  same : ∀ a, ¬ S.Has a → ¬ T.Has a → t.own.Free s₀.regs a → t.other.Free t₀.regs a → now.mem a = wait.mem a

/-- Some numbers fit the rows. They need not be those of a run. -/
structure Two.Filled (vs : List Word) (t : Two) : Prop where
  rows : t.rows.Sound vs anywhere
  own : ∃ r val, t.own.Holds vs r val
  other : ∃ r val, t.other.Holds vs r val

variable {f : Function} {S T : Stack} {s₀ t₀ now wait : RV32.State} {vs vs' : List Word} {t t' : Two}
  {h : Half} {s : Paths}

theorem Two.Holds.filled (holds : t.Holds f S T s₀ t₀ vs now wait) : t.Filled vs :=
  ⟨holds.rows, ⟨_, _, holds.own.holds⟩, ⟨_, _, holds.other.holds⟩⟩

theorem Half.At.mono (own : h.At f S s₀ vs now) (le : vs <+: vs') : h.At f S s₀ vs' now :=
  ⟨own.holds.mono le, fun i => (own.start i).mono le, own.keys⟩

theorem Half.key_holds {reg : Reg} {offset : Word} {k : Nat} (sound : s.Sound vs anywhere)
    (own : h.At f S s₀ vs now) (hk : h.key f s reg offset = some k) :
    keyAddress s₀.regs k = read now.regs reg + offset := by
  obtain ⟨t, ht, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨y, hy, hk⟩ := Option.bind_eq_some_iff.1 hk
  rw [Sat.ready_eq] at hk
  cases same : (startRow f h.shift (y % 32)).beq y <;> rw [same] at hk <;> cases hk
  have same := Nat.eq_of_beq_eq_true same
  have hr := starts_getD vs
  have start := own.start (.ofNat 5 (y % 32)) _ hr
  have small : (BitVec.ofNat 5 (y % 32)).toNat = y % 32 := by rw [BitVec.toNat_ofNat]; omega
  rw [small, same] at start
  have now' := own.holds.reg reg _ hr
  have total := (Total.ofRow_holds (sound.sums _ hr) ht).trans (Total.alone_holds hy)
  have := keyAddress_keyOf s₀.regs (.ofNat 5 (y % 32)) (.ofNat 32 t + offset)
  rw [small] at this
  rw [this, ← start, ← now', total, BitVec.add_assoc]

/-! ### Keys and addresses -/

theorem keyAddress_add (r : Regs) (k j : Nat) (fits : k % 4294967296 + j < 4294967296) :
    keyAddress r (k + j) = keyAddress r k + .ofNat 32 j := by
  have : (k + j) / 4294967296 = k / 4294967296 := by omega
  rw [keyAddress, keyAddress, this, BitVec.ofNat_add, BitVec.add_assoc]

/-- An address in the stack frame, counted from the first stack pointer. -/
theorem frame_address {stack k n : Nat} {r : Regs} (frame : inFrame stack k n = true)
    (room : stack ≤ (read r 2#5).toNat) :
    k / 4294967296 = 2 ∧ 4294967296 - stack ≤ k % 4294967296 ∧ k % 4294967296 + n ≤ 4294967296 ∧
      (0 < n → (keyAddress r k).toNat + 4294967296 = (read r 2#5).toNat + k % 4294967296) := by
  simp only [inFrame, Bool.and_eq_true, Nat.ble_eq] at frame
  obtain ⟨⟨reg, low⟩, high⟩ := frame
  have reg : k / 4294967296 = 2 := Nat.eq_of_beq_eq_true reg
  refine ⟨reg, low, high, fun some => ?_⟩
  have := (read r 2#5).isLt
  rw [keyAddress, reg, BitVec.toNat_add, BitVec.toNat_ofNat]
  show ((read r 2#5).toNat + _) % _ + _ = _
  omega

theorem keysFrom_get {k n j x : Nat} (hx : (keysFrom k n)[j]? = some x) : x = k + j ∧ j < n := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  simp [keysFrom] at hlt ⊢
  exact hlt

theorem keysFrom_length (k n : Nat) : (keysFrom k n).length = n := by simp [keysFrom]

theorem keysFrom_mem {k n x : Nat} : x ∈ keysFrom k n ↔ ∃ j < n, k + j = x := by simp [keysFrom]

/-- What a load of keys that follow each other reads. -/
theorem valueOf_keysFrom {r : Regs} {m : Mem} {k n : Nat} (few : n ≤ 4) (fits : k % 4294967296 + n ≤ 4294967296) :
    valueOf (bytesOf r m) (keysFrom k n) = readMem m (keyAddress r k) n := by
  unfold valueOf
  rw [keysFrom_length]
  have (a : Word) : keyAddress r k + a = keyAddress r k + a := rfl
  suffices h : ∀ m' : Mem, (∀ j < n, m' (0#32 + .ofNat 32 j) = m (keyAddress r k + .ofNat 32 j)) →
      readMem m' 0#32 n = readMem m (keyAddress r k) n from by
    refine h _ fun j hj => ?_
    have small : (0#32 + BitVec.ofNat 32 j).toNat = j := by rw [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    have there : (keysFrom k n)[j]? = some (k + j) := by simp [keysFrom, hj]
    simp only [small, List.getD, there, Option.getD_some, bytesOf]
    rw [keyAddress_add _ _ _ (by omega)]
  intro m' same
  clear this few fits
  generalize 0#32 = a at same ⊢
  generalize keyAddress r k = b at same ⊢
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have first := same 0 (Nat.zero_lt_succ n)
    simp only [BitVec.add_zero] at first
    rw [readMem, readMem, first, ih (a + 1#32) (b + 1#32) fun j hj => ?_]
    have := same (j + 1) (Nat.succ_lt_succ hj)
    rwa [add_next a, add_next b] at this

/-- Two bytes of the stack frame at one address have the same key. -/
theorem frame_unique {stack k k' : Nat} {r : Regs} (frame : inFrame stack k 1 = true)
    (frame' : inFrame stack k' 1 = true) (room : stack ≤ (read r 2#5).toNat)
    (same : keyAddress r k = keyAddress r k') : k = k' := by
  obtain ⟨reg, _, _, address⟩ := frame_address frame room
  obtain ⟨reg', _, _, address'⟩ := frame_address frame' room
  have := address Nat.one_pos
  have := address' Nat.one_pos
  rw [same] at *
  omega

theorem inFrame_byte {stack k n j : Nat} (frame : inFrame stack k n = true) (hj : j < n) :
    inFrame stack (k + j) 1 = true := by
  simp only [inFrame, Bool.and_eq_true, Nat.ble_eq] at *
  obtain ⟨⟨reg, low⟩, high⟩ := frame
  have reg := Nat.eq_of_beq_eq_true reg
  exact ⟨⟨by rw [show (k + j) / 4294967296 = 2 by omega]; rfl, by omega⟩, by omega⟩

/-! ### One instruction -/

theorem Two.reach_same {k n : Nat} (hr : t.reach f k n = some t') :
    t' = t ∧ inFrame f.stack k n = true ∧ k % n = 0 := by
  unfold Two.reach at hr
  cases ok : inFrame f.stack k n && (k % n).beq 0 <;> rw [ok] at hr <;> cases hr
  have ⟨frame, whole⟩ := Bool.and_eq_true_iff.1 ok
  exact ⟨rfl, frame, Nat.eq_of_beq_eq_true whole⟩

/-- The code may use the stack frame. -/
theorem frame_allowed {k n : Nat} {store : Bool} (ready : f.Ready S s₀.regs) (frame : inFrame f.stack k n = true)
    (whole : k % n = 0) (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    allowed (f.regions s₀.regs) (keyAddress s₀.regs k) n store = true := by
  have room : f.stack ≤ (read s₀.regs 2#5).toNat := Nat.le_of_add_left_le ready.room
  obtain ⟨reg, low, high, address⟩ := frame_address frame room
  have address := address (by omega)
  have aligned := ready.aligned
  have := (read s₀.regs 2#5).isLt
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by rcases hn with rfl | rfl | rfl <;> omega, List.any_eq_true.2 ⟨_, .head _, ?_⟩⟩
  simp only [Bool.or_true, Bool.and_true, decide_eq_true_eq, Region.Has]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- What both the run and any other numbers give behind an instruction. -/
theorem Two.exec_holds {i : Instr} {e : Encoded} (ready : f.Ready S s₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait)
    (decoded : e.decode = some i) (run : t.exec f i = some t') :
    ∃ vs' now', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧
      RV32.step [e] (f.regions s₀.regs) 0 now = some (.at 1 now') := by
  have room : f.stack ≤ (read s₀.regs 2#5).toNat := Nat.le_of_add_left_le ready.room
  have plain (run : (t.own.calculate t.rows i).map (fun (own, rows) => { t with own, rows }) = some t')
      (step : RV32.step [e] (f.regions s₀.regs) 0 now = some (.at 1 ⟨RV32.exec now.regs i, now.mem⟩)) :
      ∃ vs' now', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧
        RV32.step [e] (f.regions s₀.regs) 0 now = some (.at 1 now') := by
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run
    cases same
    obtain ⟨vs', le, sound, shift, cells, own'⟩ := Half.calculate_holds holds.own.holds holds.rows did
    exact ⟨vs', ⟨RV32.exec now.regs i, now.mem⟩, le, ⟨sound, ⟨own', fun i => shift ▸ (holds.own.start i).mono le,
      cells ▸ holds.own.keys⟩,
      holds.other.mono le, fun a l r free => holds.same a l r fun k z mem => free k z (cells ▸ mem)⟩, step⟩
  cases i with
  | load op rd rs1 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨t1, reached, run2⟩ := Option.bind_eq_some_iff.1 run1
    obtain ⟨rfl, frame, whole⟩ := reach_same reached
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run2
    cases same
    have few : op.size ≤ 4 := by cases op <;> decide
    have address := Half.key_holds holds.rows holds.own hk
    have ok := frame_allowed (store := false) ready frame whole (by cases op <;> decide)
    obtain ⟨vs', le, sound, shift, cells, own'⟩ :=
      Half.load_holds holds.own.holds holds.rows (by rwa [keysFrom_length]) did
    rw [valueOf_keysFrom few (frame_address frame room).2.2.1, address] at own'
    refine ⟨vs', ⟨write now.regs rd (op.extend (readMem now.mem (read now.regs rs1 + offset) op.size)), now.mem⟩, le,
      ⟨sound, ⟨own', fun i => shift ▸ (holds.own.start i).mono le, cells ▸ holds.own.keys⟩,
        holds.other.mono le, fun a l r free => holds.same a l r fun k z mem => free k z (cells ▸ mem)⟩, ?_⟩
    rw [address] at ok
    simp only [RV32.step, List.getElem?_cons_zero, Option.bind_some, decoded, ok, ↓reduceIte]
  | store op rs1 rs2 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨t1, reached, same⟩ := Option.map_eq_some_iff.1 run1
    obtain ⟨rfl, frame, whole⟩ := reach_same reached
    have few : op.size ≤ 4 := by cases op <;> decide
    have address := Half.key_holds holds.rows holds.own hk
    have ok := frame_allowed (store := true) ready frame whole (by cases op <;> decide)
    have fits := (frame_address frame room).2.2.1
    let mem' := writeMem now.mem (keyAddress s₀.regs k) (read now.regs rs2) op.size
    have byte (j : Nat) (hj : j < op.size) : keyAddress s₀.regs (k + j) = keyAddress s₀.regs k + .ofNat 32 j :=
      keyAddress_add _ _ _ (by omega)
    obtain ⟨vs', le, sound, shift, ⟨zs, long, cells⟩, own'⟩ :=
      Half.store_holds (rs2 := rs2) (keys := keysFrom k op.size) (val' := bytesOf s₀.regs mem') holds.own.holds
        holds.rows (by rwa [keysFrom_length])
        (fun j k' hk' => by
          obtain ⟨rfl, hj⟩ := keysFrom_get hk'
          rw [bytesOf, byte j hj]
          exact write_byte _ _ _ few hj)
        (fun k' z mem not => write_other _ _ _ _ _ fun j hj same => not (by
          rw [← byte j hj] at same
          rw [frame_unique (holds.own.keys k' z mem) (inFrame_byte frame hj) room same]
          exact keysFrom_mem.2 ⟨j, hj, rfl⟩))
    split at same
    rename_i own rows stored
    cases same
    rw [stored] at sound shift cells own'
    simp only at sound shift cells own'
    refine ⟨vs', ⟨now.regs, mem'⟩, le, ⟨sound, ⟨own', fun i => shift ▸ (holds.own.start i).mono le, ?_⟩,
      holds.other.mono le, fun a l r free free' => ?_⟩, ?_⟩
    · intro k' z mem
      rcases putCells_mem long (cells ▸ mem) with ⟨j, _, hk', _⟩ | ⟨_, mem⟩
      · obtain ⟨rfl, hj⟩ := keysFrom_get hk'
        exact inFrame_byte frame hj
      · exact holds.own.keys k' z mem
    · have out (j : Nat) (hj : j < op.size) : a ≠ keyAddress s₀.regs (k + j) := by
        obtain ⟨z, hz⟩ := putCells_new (cells := t1.own.cells) long (keysFrom_mem.2 ⟨j, hj, rfl⟩)
        exact free _ z (cells ▸ hz)
      refine (write_other _ _ _ _ _ fun j hj => byte j hj ▸ out j hj).trans (holds.same a l r (fun k' z mem => ?_) free')
      by_cases new : k' ∈ keysFrom k op.size
      · obtain ⟨j, hj, rfl⟩ := keysFrom_mem.1 new
        exact out j hj
      · exact free k' z (cells ▸ putCells_old mem new)
    · rw [address] at ok
      simp [RV32.step, decoded, ok, mem', address]
  | branch | jump | ret => cases run
  | reg | imm | lui => exact plain run (by simp [RV32.step, decoded])

/-- Rows behind an instruction can always be filled. -/
theorem Two.exec_filled {i : Instr} (filled : t.Filled vs) (run : t.exec f i = some t') :
    ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
  obtain ⟨sound, ⟨r, val, holds⟩, ⟨q, val', other⟩⟩ := filled
  have plain (run : (t.own.calculate t.rows i).map (fun (own, rows) => { t with own, rows }) = some t') :
      ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run
    cases same
    obtain ⟨vs', le, sound, _, _, own'⟩ := Half.calculate_holds holds sound did
    exact ⟨vs', le, sound, ⟨_, _, own'⟩, ⟨_, _, other.mono le⟩⟩
  cases i with
  | load op rd rs1 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨t1, reached, run2⟩ := Option.bind_eq_some_iff.1 run1
    obtain ⟨rfl, _⟩ := reach_same reached
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run2
    cases same
    obtain ⟨vs', le, sound, _, _, own'⟩ :=
      Half.load_holds holds sound (by rw [keysFrom_length]; cases op <;> decide) did
    exact ⟨vs', le, sound, ⟨_, _, own'⟩, ⟨_, _, other.mono le⟩⟩
  | store op rs1 rs2 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨t1, reached, same⟩ := Option.map_eq_some_iff.1 run1
    obtain ⟨rfl, _⟩ := reach_same reached
    obtain ⟨vs', le, sound, _, _, own'⟩ :=
      Half.store_holds (rs2 := rs2) (keys := keysFrom k op.size)
        (val' := fun k' => if k' ∈ keysFrom k op.size then .ofNat 8 (read r rs2 >>> (8 * (k' - k))).toNat else val k')
        holds sound (by rw [keysFrom_length]; cases op <;> decide)
        (fun j k' hk' => by
          obtain ⟨rfl, hj⟩ := keysFrom_get hk'
          rw [ite_eq_left (keysFrom_mem.2 ⟨j, hj, rfl⟩), Nat.add_sub_cancel_left, byteOf]
          refine BitVec.eq_of_toNat_eq ?_
          rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).trans
            (Nat.and_two_pow_sub_one_eq_mod _ 8).symm)
        (fun k' z _ not => ite_eq_right not)
    split at same
    rename_i own rows stored
    cases same
    rw [stored] at sound own'
    exact ⟨vs', le, sound, ⟨_, _, own'⟩, ⟨_, _, other.mono le⟩⟩
  | branch | jump | ret => cases run
  | reg | imm | lui => exact plain run

theorem Paths.constant_holds {x : Nat} {v u : Word} (sound : s.Sound vs anywhere) (hv : s.constant x = some v)
    (hx : Puts vs x u) : u = v := by
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.1 hv
  have hr := starts_getD vs
  exact (hx _ hr).symm.trans ((Total.ofRow_holds (sound.sums _ hr) ht).trans (Total.number_holds hv))

/-! ### From one point to the next -/

theorem Where.goTo_stands (side : Side) (pc : Word) (back : List Word) :
    (Where.goTo side.named pc back).Stands vs now (side.goTo pc back now) := by
  unfold Where.goTo Side.goTo
  cases side.named.find? (·.1 = pc) with
  | none => exact .at
  | some p => exact .call

theorem Where.comeBack_stands {side : Side} {ra : Nat} {v : Word} {back : List Word} {w : Where}
    (sound : s.Sound vs anywhere) (hv : Puts vs ra v) (hw : Where.comeBack side.named s ra back = some w) :
    w.Stands vs now (side.comeBack v back now) := by
  cases back with
  | nil => cases hw; exact .exit hv
  | cons latest rest =>
    obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
    cases Paths.constant_holds sound hu hv
    unfold Side.comeBack
    dsimp only
    split at hw
    · rename_i same
      cases hw
      rw [ite_eq_left same]
      exact goTo_stands side latest rest
    · cases hw

theorem Two.next_holds {side : Side} {pc : Word} {back : List Word} {w : Where} (memory : side.memory = f.regions s₀.regs)
    (ready : f.Ready S s₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait)
    (run : t.next f side.code side.named pc back = some (w, t')) :
    ∃ vs' now', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧ w.Stands vs' now' (side.next pc back now) := by
  obtain ⟨i, fetched, run⟩ := Option.bind_eq_some_iff.1 run
  unfold Side.next
  rw [fetched]
  dsimp only at run ⊢
  cases jumps : callOffset i with
  | some offset =>
    rw [jumps] at run
    dsimp only at run ⊢
    obtain ⟨vs', le, sound, _, hz⟩ := Paths.number_holds holds.rows (pc + .ofNat 32 i.size)
    rw [Sat.ready_eq] at run
    cases run
    refine ⟨vs', ⟨write now.regs 1#5 (pc + .ofNat 32 i.size), now.mem⟩, le, ⟨sound, ⟨⟨fun j rows hr => ?_, ?_⟩, ?_, ?_⟩,
      holds.other.mono le, holds.same⟩, Where.goTo_stands side ..⟩
    · exact setRow_fits (rd := 1#5) (fun j => (holds.own.holds.reg j).mono le rows hr) (hz rows hr) j
    · exact fun k z hz => (holds.own.holds.cell k z hz).mono le
    · exact fun j => (holds.own.start j).mono le
    · exact holds.own.keys
  | none =>
    rw [jumps] at run
    cases decoded : i.decode with
    | none => rw [decoded] at run; cases run
    | some instr =>
      rw [decoded] at run
      have plain (run : (t.exec f instr).map (.goTo side.named (pc + .ofNat 32 i.size) back, ·) = some (w, t')) :
          ∃ vs' now', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧
            w.Stands vs' now' (match RV32.step [i] side.memory 0 now with
              | some (.at _ s) => side.goTo (pc + .ofNat 32 i.size) back s
              | _ => .stuck) := by
        obtain ⟨t1, did, same⟩ := Option.map_eq_some_iff.1 run
        cases same
        obtain ⟨vs', now', le, holds', step⟩ := exec_holds ready holds decoded did
        rw [memory, step]
        exact ⟨vs', now', le, holds', Where.goTo_stands side ..⟩
      cases instr with
      | branch => cases run
      | jump offset => cases run; exact ⟨vs, now, List.prefix_rfl, holds, Where.goTo_stands side ..⟩
      | ret =>
        dsimp only at run ⊢
        rw [Sat.ready_eq] at run
        obtain ⟨w1, come, same⟩ := Option.map_eq_some_iff.1 run
        cases same
        exact ⟨vs, now, List.prefix_rfl, holds, Where.comeBack_stands holds.rows (holds.own.holds.reg 1#5) come⟩
      | reg | imm | lui | load | store => exact plain run

/-- A followed run stops where the real one does. -/
theorem Two.run_holds {side : Side} {w w' : Where} {p : Point} (memory : side.memory = f.regions s₀.regs)
    (ready : f.Ready S s₀.regs) {n : Nat} (holds : t.Holds f S T s₀ t₀ vs now wait) (stands : w.Stands vs now p)
    (run : t.run f side.code side.named n w = some (w', t')) :
    ∃ vs' now' x, vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧ w'.Stands vs' now' x ∧ side.Stops p x := by
  induction n generalizing t vs now w p with
  | zero => cases run
  | succ n ih =>
    cases stands with
    | «at» =>
      unfold Two.run at run
      rw [readyWord_eq, Paths.ready_eq] at run
      obtain ⟨⟨w1, t1⟩, step, rest⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨vs1, now1, le1, holds1, stands1⟩ := next_holds memory ready holds step
      obtain ⟨vs', now', x, le, holds', stands', stops⟩ := ih holds1 stands1 rest
      exact ⟨vs', now', x, le1.trans le, holds', stands', .next stops⟩
    | call => cases run; exact ⟨vs, now, _, List.prefix_rfl, holds, .call, .call⟩
    | exit hz => cases run; exact ⟨vs, now, _, List.prefix_rfl, holds, .exit hz, .exit⟩

/-- The rows of a followed run can always be filled. -/
theorem Two.run_filled {code : List Piece} {named : List (Word × Function)} {w w' : Where} {n : Nat}
    (filled : t.Filled vs) (run : t.run f code named n w = some (w', t')) : ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
  induction n generalizing t vs w with
  | zero => cases run
  | succ n ih =>
    cases w with
    | «at» pc back =>
      unfold Two.run at run
      rw [readyWord_eq, Paths.ready_eq] at run
      obtain ⟨⟨w1, t1⟩, step, rest⟩ := Option.bind_eq_some_iff.1 run
      suffices h : ∃ vs1, vs <+: vs1 ∧ t1.Filled vs1 from by
        obtain ⟨vs1, le1, filled1⟩ := h
        obtain ⟨vs', le, filled'⟩ := ih filled1 rest
        exact ⟨vs', le1.trans le, filled'⟩
      obtain ⟨i, -, step⟩ := Option.bind_eq_some_iff.1 step
      dsimp only at step
      cases jumps : callOffset i with
      | some offset =>
        rw [jumps] at step
        obtain ⟨sound, ⟨r, val, own⟩, ⟨q, val', other⟩⟩ := filled
        dsimp only at step
        obtain ⟨vs', le, sound, _, hz⟩ := Paths.number_holds sound (pc + .ofNat 32 i.size)
        rw [Sat.ready_eq] at step
        cases step
        exact ⟨vs', le, sound, ⟨write r 1#5 (pc + .ofNat 32 i.size), val, fun j rows hr =>
          setRow_fits (rd := 1#5) (fun j => (own.reg j).mono le rows hr) (hz rows hr) j,
          fun k z hz => (own.cell k z hz).mono le⟩, ⟨_, _, other.mono le⟩⟩
      | none =>
        rw [jumps] at step
        cases decoded : i.decode with
        | none => rw [decoded] at step; cases step
        | some instr =>
          rw [decoded] at step
          have plain (step : (t.exec f instr).map (.goTo named (pc + .ofNat 32 i.size) back, ·) = some (w1, t1)) :
              ∃ vs1, vs <+: vs1 ∧ t1.Filled vs1 := by
            obtain ⟨t2, did, same⟩ := Option.map_eq_some_iff.1 step
            cases same
            exact exec_filled filled did
          cases instr with
          | branch => cases step
          | jump offset => cases step; exact ⟨vs, List.prefix_rfl, filled⟩
          | ret =>
            dsimp only at step
            rw [Sat.ready_eq] at step
            obtain ⟨w2, _, same⟩ := Option.map_eq_some_iff.1 step
            cases same
            exact ⟨vs, List.prefix_rfl, filled⟩
          | reg | imm | lui | load | store => exact plain step
    | call => cases run; exact ⟨vs, List.prefix_rfl, filled⟩
    | exit => cases run; exact ⟨vs, List.prefix_rfl, filled⟩

end Matchmark.Prove.Sat
