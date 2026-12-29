/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Keys
import Matchmark.Prove.Sat.Paths

/-!
# From one call to the next

`run` follows one side with rows for its numbers, up to the next call of a function that is only named, to its end, or to
a branch that the rows do not decide.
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

/--
Bytes that are the same on both sides, unless one of the sides has a cell for the byte. The numbers are the keys of the
first byte, on the side that runs and on the one that waits.
-/
structure Tie where
  own : Nat
  other : Nat
  size : Nat

/-- The two sides, the one that runs and the one that waits. -/
structure Two where
  own : Half
  other : Half
  rows : Paths
  ties : List Tie

/-- Whether none of these `n` bytes has a cell, whatever the registers held at the start. -/
def Half.clear (h : Half) (f : Function) (k n : Nat) : Bool := h.cells.all fun c => separate f k n c.1 1

/-- Bytes that a store to these `n` bytes may have changed are not known. -/
def Half.blur (h : Half) (f : Function) (k n : Nat) : Half :=
  bif h.clear f k n then h
  else { h with cells := h.cells.map fun c => bif separate f k n c.1 1 then c else (c.1, none) }

/-- The key on the other side of the byte with key `k`. -/
def Tie.partner (tie : Tie) (k : Nat) : Option Nat :=
  bif (tie.own / 4294967296).beq (k / 4294967296) && (keyFrom tie.own k).blt tie.size then
    some (keyPlus tie.other (keyFrom tie.own k))
  else none

/-- If the byte is the same on both sides, it gets one row for both. -/
def Two.meet (f : Function) (t : Two) (k : Nat) : Option Two :=
  match t.ties.findSome? fun tie => (tie.partner k).bind fun k' =>
      bif t.own.clear f k 1 && t.other.clear f k' 1 then some k' else none with
  | some k' => match t.rows.unknownByte with
    | (z, rows) => some { t with
        own := { t.own with cells := (k, some z) :: t.own.cells }
        other := { t.other with cells := (k', some z) :: t.other.cells }
        rows }
  | none => some t

def Two.meets (f : Function) : List Nat → Two → Option Two
  | [], t => some t
  | k :: ks, t => (t.meet f k).bind (meets f ks)

/-- One instruction that neither jumps nor returns. -/
def Two.exec (f : Function) (t : Two) : Instr → Option Two
  | .load op rd rs1 offset =>
    (t.own.key f t.rows rs1 offset).bind fun k => ready k fun k =>
      bif mayUse f k op.size false then
        (t.meets f (keysFrom k op.size)).bind fun t =>
          (t.own.load t.rows op rd (keysFrom k op.size)).map fun (own, rows) => { t with own, rows }
      else none
  | .store op rs1 rs2 offset =>
    (t.own.key f t.rows rs1 offset).bind fun k => ready k fun k =>
      bif mayUse f k op.size true then
        match (t.own.blur f k op.size).store t.rows rs2 (keysFrom k op.size) with
        | (own, rows) => some { t with own, rows }
      else none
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

/-- A place with these registers, for what `Paths` says about branches -/
def Half.place (h : Half) : Place := ⟨0, 0, ⟨h.row 0, 0, true⟩, h.row⟩

/-- One instruction at this address, and where the run is then. A branch has to go the same way in every run. -/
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
    | none, some (.branch c a b offset) => (t.rows.decided t.own.place c a b).map fun taken =>
        (.goTo named (bif taken then pc + offset else after) back, t)
    | none, some .ret => ready (t.own.row 1) fun ra => (Where.comeBack named t.rows ra back).map (·, t)
    | none, some i => (t.exec f i).map (.goTo named after back, ·)
    | none, none => none

/-- `go pc`, with the number worked out first. -/
def readyWord {α : Type} (pc : Word) (go : Word → α) : α := ready pc.toNat fun n => go (.ofNat 32 n)

theorem readyWord_eq {α : Type} (pc : Word) (go : Word → α) : readyWord pc go = go pc := by
  rw [readyWord, Sat.ready_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/--
Follows one side for at most so many instructions, up to the next call, to the end, or to an instruction that `next` does
not follow.
-/
def Two.run (f : Function) (code : List Piece) (named : List (Word × Function)) :
    Nat → Where → Two → Option (Where × Two)
  | 0, _, _ => none
  | n + 1, .at pc back, t =>
    readyWord pc fun pc => t.rows.ready fun rows =>
      match Two.next f code named { t with rows } pc back with
      | some (w, t) => run f code named n w t
      | none => some (.at pc back, { t with rows })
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

/-- The byte at this address has no cell. -/
def Half.Free (h : Half) (r : Regs) (a : Word) : Prop := ∀ c ∈ h.cells, a ≠ keyAddress r c.1

/-- The byte at `a` on one side and the byte at `b` on the other are the same, if they have no cells. -/
inductive Tied (S T : Stack) (r q : Regs) (ties : List Tie) : Word → Word → Prop
  | outside {a : Word} (left : ¬ S.Has a) (right : ¬ T.Has a) : Tied S T r q ties a a
  | tie {tie : Tie} (mem : tie ∈ ties) {j : Nat} (hj : j < tie.size) :
      Tied S T r q ties (keyAddress r tie.own + .ofNat 32 j) (keyAddress q tie.other + .ofNat 32 j)

/-- What is true of one side between two calls. It began in `s₀`, on the stack `S`. -/
structure Half.At (f : Function) (S : Stack) (s₀ : RV32.State) (vs : List Word) (h : Half) (now : RV32.State) :
    Prop where
  holds : h.Holds vs now.regs (bytesOf s₀.regs now.mem)
  start : ∀ i : Reg, Puts vs (startRow f h.shift i.toNat) (read s₀.regs i)
  keys : ∀ c ∈ h.cells, Here f c.1 1

/-- What is true of both sides. The one that runs is in the state `now`, and the other one in the state `wait`. -/
structure Two.Holds (f : Function) (S T : Stack) (s₀ t₀ : RV32.State) (vs : List Word) (t : Two)
    (now wait : RV32.State) :
    Prop where
  rows : t.rows.Sound vs anywhere
  own : t.own.At f S s₀ vs now
  other : t.other.At f T t₀ vs wait
  same : ∀ a b, Tied S T s₀.regs t₀.regs t.ties a b → t.own.Free s₀.regs a → t.other.Free t₀.regs b →
    now.mem a = wait.mem b
  tied : ∀ tie ∈ t.ties, Here f tie.own tie.size ∧ Here f tie.other tie.size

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

/-! ### One instruction -/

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

theorem of_bif {α : Type} {b : Bool} {x : Option α} {y : α} (h : (bif b then x else none) = some y) :
    b = true ∧ x = some y := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => cases h

theorem Half.clear_holds {k n j : Nat} (ready : f.Ready S s₀.regs) (keys : ∀ c ∈ h.cells, Here f c.1 1)
    (here : Here f k n) (clear : h.clear f k n = true) (hj : j < n) :
    h.Free s₀.regs (keyAddress s₀.regs k + .ofNat 32 j) := fun c mem => by
  have := separate_holds ready here (keys c mem) (List.all_eq_true.1 clear c mem) hj Nat.one_pos
  rwa [BitVec.add_zero] at this

theorem Half.blur_cells {k n : Nat} :
    (∀ c ∈ (h.blur f k n).cells, ∃ c' ∈ h.cells, c.1 = c'.1 ∧ (c.2 = none ∨ c = c' ∧ separate f k n c.1 1 = true)) ∧
      ∀ c ∈ h.cells, ∃ c' ∈ (h.blur f k n).cells, c'.1 = c.1 := by
  unfold Half.blur
  cases clear : h.clear f k n with
  | true => exact ⟨fun c mem => ⟨c, mem, rfl, .inr ⟨rfl, List.all_eq_true.1 clear c mem⟩⟩, fun c mem => ⟨c, mem, rfl⟩⟩
  | false =>
    rw [Bool.cond_false]
    refine ⟨fun c mem => ?_, fun c mem => ⟨_, List.mem_map.2 ⟨c, mem, rfl⟩, ?_⟩⟩
    · obtain ⟨c', old, rfl⟩ := List.mem_map.1 mem
      refine ⟨c', old, ?_⟩
      cases apart : separate f k n c'.1 1
      · exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inr ⟨rfl, apart⟩⟩
    · cases separate f k n c.1 1 <;> rfl

theorem Half.blur_shift {k n : Nat} : (h.blur f k n).shift = h.shift ∧ (h.blur f k n).row = h.row := by
  unfold Half.blur
  cases h.clear f k n <;> exact ⟨rfl, rfl⟩

theorem Half.Holds.blur {k n : Nat} {r : Regs} {val : Nat → BitVec 8} (holds : h.Holds vs r val) :
    (h.blur f k n).Holds vs r val :=
  ⟨fun i => by rw [blur_shift.2]; exact holds.reg i, fun k z mem => by
    obtain ⟨c, old, _, no | ⟨rfl, _⟩⟩ := blur_cells.1 _ mem
    · cases no
    · exact holds.cell k z old⟩

theorem Tie.partner_holds {tie : Tie} {k k' : Nat} (hk : tie.partner k = some k') : ∃ j < tie.size,
    k' = keyPlus tie.other j ∧ (∀ r, keyAddress r k = keyAddress r tie.own + .ofNat 32 j) ∧
      ∀ r, keyAddress r k' = keyAddress r tie.other + .ofNat 32 j := by
  unfold Tie.partner at hk
  cases ok : (tie.own / 4294967296).beq (k / 4294967296) && (keyFrom tie.own k).blt tie.size <;> rw [ok] at hk <;>
    cases hk
  obtain ⟨reg, small⟩ := Bool.and_eq_true_iff.1 ok
  exact ⟨_, by simpa [Nat.blt_eq] using small, rfl, fun r => keyAddress_from r (Nat.eq_of_beq_eq_true reg),
    fun r => keyAddress_plus r ..⟩

/-- What `meet` finds. -/
theorem Two.meet_eq {k : Nat} (run : t.meet f k = some t') : t' = t ∨ ∃ tie ∈ t.ties, ∃ k', tie.partner k = some k' ∧
    t.own.clear f k 1 = true ∧ t.other.clear f k' 1 = true ∧
      t' = ⟨{ t.own with cells := (k, some t.rows.unknownByte.1) :: t.own.cells },
        { t.other with cells := (k', some t.rows.unknownByte.1) :: t.other.cells }, t.rows.unknownByte.2, t.ties⟩ := by
  unfold Two.meet at run
  split at run
  · rename_i k' found
    obtain ⟨tie, mem, found⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨k1, partner, found⟩ := Option.bind_eq_some_iff.1 found
    cases clear : t.own.clear f k 1 && t.other.clear f k1 1 <;> rw [clear] at found <;> cases found
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.1 clear
    cases run
    exact .inr ⟨tie, mem, k', partner, left, right, rfl⟩
  · cases run; exact .inl rfl

theorem Two.meet_holds {k : Nat} (left : f.Ready S s₀.regs) (right : f.Ready T t₀.regs) (hk : Here f k 1)
    (holds : t.Holds f S T s₀ t₀ vs now wait) (run : t.meet f k = some t') :
    ∃ vs', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now wait := by
  rcases meet_eq run with rfl | ⟨tie, mem, k', partner, clear, clear', rfl⟩
  · exact ⟨vs, List.prefix_rfl, holds⟩
  obtain ⟨j, hj, plus, address, address'⟩ := Tie.partner_holds partner
  have hk' : Here f k' 1 := plus ▸ (holds.tied tie mem).2.plus hj
  obtain ⟨vs1, le1, sound, hz⟩ := Paths.unknownByte_holds holds.rows (bytesOf s₀.regs now.mem k)
  have same : bytesOf s₀.regs now.mem k = bytesOf t₀.regs wait.mem k' := by
    have free := Half.clear_holds left holds.own.keys hk clear Nat.one_pos
    have free' := Half.clear_holds right holds.other.keys hk' clear' Nat.one_pos
    rw [BitVec.add_zero] at free free'
    unfold bytesOf
    rw [address] at free ⊢
    rw [address'] at free' ⊢
    exact holds.same _ _ (.tie mem hj) free free'
  have own := holds.own.mono le1
  have other := holds.other.mono le1
  refine ⟨vs1, le1, ⟨sound, ⟨⟨own.holds.reg, fun k1 z1 mem => ?_⟩, own.start, fun c mem => ?_⟩,
    ⟨⟨other.holds.reg, fun k1 z1 mem => ?_⟩, other.start, fun c mem => ?_⟩,
    fun a b tied free free' => holds.same a b tied (fun c mem => free c (.tail _ mem))
      fun c mem => free' c (.tail _ mem), holds.tied⟩⟩
  · rcases List.mem_cons.1 mem with new | mem
    · cases new; exact hz
    · exact own.holds.cell k1 z1 mem
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact hk
    · exact own.keys c mem
  · rcases List.mem_cons.1 mem with new | mem
    · cases new; exact same ▸ hz
    · exact other.holds.cell k1 z1 mem
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact hk'
    · exact other.keys c mem

theorem Two.meets_holds {keys : List Nat} (left : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (here : ∀ k ∈ keys, Here f k 1) (holds : t.Holds f S T s₀ t₀ vs now wait) (run : t.meets f keys = some t') :
    ∃ vs', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now wait := by
  induction keys generalizing t vs with
  | nil => cases run; exact ⟨vs, List.prefix_rfl, holds⟩
  | cons k ks ih =>
    obtain ⟨t1, met, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨vs1, le1, holds⟩ := meet_holds left right (here k (.head _)) holds met
    obtain ⟨vs', le, holds⟩ := ih (fun k hk => here k (.tail _ hk)) holds run
    exact ⟨vs', le1.trans le, holds⟩

theorem Two.meets_filled {keys : List Nat} (filled : t.Filled vs) (run : t.meets f keys = some t') :
    ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
  induction keys generalizing t vs with
  | nil => cases run; exact ⟨vs, List.prefix_rfl, filled⟩
  | cons k ks ih =>
    obtain ⟨t1, met, run⟩ := Option.bind_eq_some_iff.1 run
    suffices h : ∃ vs1, vs <+: vs1 ∧ t1.Filled vs1 from by
      obtain ⟨vs1, le1, filled⟩ := h
      obtain ⟨vs', le, filled⟩ := ih filled run
      exact ⟨vs', le1.trans le, filled⟩
    rcases meet_eq met with rfl | ⟨_, _, k', _, _, clear, rfl⟩
    · exact ⟨vs, List.prefix_rfl, filled⟩
    obtain ⟨sound, ⟨r, val, own⟩, ⟨q, val', other⟩⟩ := filled
    obtain ⟨vs1, le1, sound, hz⟩ := Paths.unknownByte_holds sound (val k)
    have own := own.mono le1
    have other := other.mono le1
    refine ⟨vs1, le1, sound, ⟨r, val, own.reg, fun k1 z1 mem => ?_⟩,
      ⟨q, fun k1 => if k1 = k' then val k else val' k1, other.reg, fun k1 z1 mem => ?_⟩⟩
    · rcases List.mem_cons.1 mem with new | mem
      · cases new; exact hz
      · exact own.cell k1 z1 mem
    · rcases List.mem_cons.1 mem with new | mem
      · cases new; rw [ite_eq_left rfl]; exact hz
      · have ne := separate_ne (List.all_eq_true.1 clear _ mem) Nat.one_pos
        rw [ite_eq_right fun same => ne same.symm]
        exact other.cell k1 z1 mem

/-- What both the run and any other numbers give behind an instruction. -/
theorem Two.exec_holds {i : Instr} {e : Encoded} (ready : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (holds : t.Holds f S T s₀ t₀ vs now wait)
    (decoded : e.decode = some i) (run : t.exec f i = some t') :
    ∃ vs' now', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧
      RV32.step [e] (f.regions s₀.regs) 0 now = some (.at 1 now') := by
  have plain (run : (t.own.calculate t.rows i).map (fun (own, rows) => { t with own, rows }) = some t')
      (step : RV32.step [e] (f.regions s₀.regs) 0 now = some (.at 1 ⟨RV32.exec now.regs i, now.mem⟩)) :
      ∃ vs' now', vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧
        RV32.step [e] (f.regions s₀.regs) 0 now = some (.at 1 now') := by
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run
    cases same
    obtain ⟨vs', le, sound, shift, cells, own'⟩ := Half.calculate_holds holds.own.holds holds.rows did
    exact ⟨vs', ⟨RV32.exec now.regs i, now.mem⟩, le, ⟨sound, ⟨own', fun i => shift ▸ (holds.own.start i).mono le,
      cells ▸ holds.own.keys⟩,
      holds.other.mono le, fun a b tied free => holds.same a b tied fun c mem => free c (cells.symm ▸ mem), holds.tied⟩,
      step⟩
  cases i with
  | load op rd rs1 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨may, run1⟩ := of_bif run1
    obtain ⟨t1, met, run2⟩ := Option.bind_eq_some_iff.1 run1
    have address := Half.key_holds holds.rows holds.own hk
    obtain ⟨ok, here, fits⟩ := mayUse_holds ready may (by cases op <;> decide)
    obtain ⟨vs1, le1, holds⟩ := meets_holds ready right (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := keysFrom_mem.1 hx
      exact here.byte hj fits) holds met
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run2
    cases same
    have few : op.size ≤ 4 := by cases op <;> decide
    obtain ⟨vs', le, sound, shift, cells, own'⟩ :=
      Half.load_holds holds.own.holds holds.rows (by rwa [keysFrom_length]) did
    rw [valueOf_keysFrom few fits, address] at own'
    refine ⟨vs', ⟨write now.regs rd (op.extend (readMem now.mem (read now.regs rs1 + offset) op.size)), now.mem⟩,
      le1.trans le, ⟨sound, ⟨own', fun i => shift ▸ (holds.own.start i).mono le, cells ▸ holds.own.keys⟩,
        holds.other.mono le, fun a b tied free => holds.same a b tied fun c mem => free c (cells.symm ▸ mem),
        holds.tied⟩, ?_⟩
    rw [address] at ok
    simp only [RV32.step, List.getElem?_cons_zero, Option.bind_some, decoded, ok, ↓reduceIte]
  | store op rs1 rs2 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨may, same⟩ := of_bif run1
    have few : op.size ≤ 4 := by cases op <;> decide
    have address := Half.key_holds holds.rows holds.own hk
    obtain ⟨ok, here, fits⟩ := mayUse_holds ready may (by cases op <;> decide)
    let mem' := writeMem now.mem (keyAddress s₀.regs k) (read now.regs rs2) op.size
    have byte (j : Nat) (hj : j < op.size) : keyAddress s₀.regs (k + j) = keyAddress s₀.regs k + .ofNat 32 j :=
      keyAddress_add _ _ _ (by omega)
    obtain ⟨blurred, stay⟩ := Half.blur_cells (h := t.own) (f := f) (k := k) (n := op.size)
    obtain ⟨vs', le, sound, shift, ⟨zs, long, cells⟩, own'⟩ :=
      Half.store_holds (rs2 := rs2) (keys := keysFrom k op.size) (val' := bytesOf s₀.regs mem')
        (h := t.own.blur f k op.size) holds.own.holds.blur
        holds.rows (by rwa [keysFrom_length])
        (fun j k' hk' => by
          obtain ⟨rfl, hj⟩ := keysFrom_get hk'
          rw [bytesOf, byte j hj]
          exact write_byte _ _ _ few hj)
        (fun k' z mem not => write_other _ _ _ _ _ fun j hj same => by
          obtain ⟨c, old, _, no | ⟨rfl, apart⟩⟩ := blurred _ mem
          · cases no
          · have := separate_holds ready here (holds.own.keys _ old) apart hj Nat.one_pos
            rw [BitVec.add_zero] at this
            exact this same.symm)
    split at same
    rename_i own rows stored
    cases same
    rw [stored] at sound shift cells own'
    simp only at sound shift cells own'
    refine ⟨vs', ⟨now.regs, mem'⟩, le, ⟨sound, ⟨own', fun i => ?_, ?_⟩, holds.other.mono le,
      fun a b tied free free' => ?_, holds.tied⟩, ?_⟩
    · rw [shift, Half.blur_shift.1]; exact (holds.own.start i).mono le
    · intro (k', z) mem
      rcases putCells_mem long (cells ▸ mem) with ⟨j, _, hk', _⟩ | ⟨_, mem⟩
      · obtain ⟨rfl, hj⟩ := keysFrom_get hk'
        exact here.byte hj fits
      · obtain ⟨c, old, same, _⟩ := blurred _ mem
        exact same ▸ holds.own.keys c old
    · have out (j : Nat) (hj : j < op.size) : a ≠ keyAddress s₀.regs (k + j) := by
        obtain ⟨z, hz⟩ :=
          putCells_new (cells := (t.own.blur f k op.size).cells) long (keysFrom_mem.2 ⟨j, hj, rfl⟩)
        exact free _ (cells ▸ hz)
      refine (write_other _ _ _ _ _ fun j hj => byte j hj ▸ out j hj).trans
        (holds.same a b tied (fun c mem => ?_) free')
      obtain ⟨c', mem, same⟩ := stay c mem
      rw [← same]
      by_cases new : c'.1 ∈ keysFrom k op.size
      · obtain ⟨j, hj, eq⟩ := keysFrom_mem.1 new
        exact eq ▸ out j hj
      · exact free c' (cells ▸ putCells_old mem new)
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
    obtain ⟨_, run1⟩ := of_bif run1
    obtain ⟨t1, met, run2⟩ := Option.bind_eq_some_iff.1 run1
    obtain ⟨vs1, le1, sound, ⟨r, val, holds⟩, ⟨q, val', other⟩⟩ :=
      meets_filled ⟨sound, ⟨r, val, holds⟩, ⟨q, val', other⟩⟩ met
    obtain ⟨⟨own, rows⟩, did, same⟩ := Option.map_eq_some_iff.1 run2
    cases same
    obtain ⟨vs', le, sound, _, _, own'⟩ :=
      Half.load_holds holds sound (by rw [keysFrom_length]; cases op <;> decide) did
    exact ⟨vs', le1.trans le, sound, ⟨_, _, own'⟩, ⟨_, _, other.mono le⟩⟩
  | store op rs1 rs2 offset =>
    obtain ⟨k, hk, run1⟩ := Option.bind_eq_some_iff.1 run
    rw [Sat.ready_eq] at run1
    obtain ⟨_, same⟩ := of_bif run1
    obtain ⟨vs', le, sound, _, _, own'⟩ :=
      Half.store_holds (rs2 := rs2) (keys := keysFrom k op.size)
        (val' := fun k' => if k' ∈ keysFrom k op.size then .ofNat 8 (read r rs2 >>> (8 * (k' - k))).toNat else val k')
        (h := t.own.blur f k op.size) holds.blur sound (by rw [keysFrom_length]; cases op <;> decide)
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

/-- What `Paths` asks of a place is true of this one: no run is there. -/
theorem Half.Holds.place {r : Regs} {val : Nat → BitVec 8} (holds : h.Holds vs r val) (m : Mem) :
    h.place.Holds vs anywhere false ⟨r, m⟩ := by
  refine ⟨fun no => (nomatch no), ⟨by simp [Half.place], fun rows hr => ?_⟩, holds_rows holds.reg fun _ _ _ no => (nomatch no)⟩
  have := holds.reg 0#5 rows hr
  simp only [Half.place, Lit.eval]
  rw [show rows (h.row 0) = 0#32 from this]
  rfl

theorem Two.next_holds {side : Side} {pc : Word} {back : List Word} {w : Where} (memory : side.memory = f.regions s₀.regs)
    (ready : f.Ready S s₀.regs) (right : f.Ready T t₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait)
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
      holds.other.mono le, holds.same, holds.tied⟩, Where.goTo_stands side ..⟩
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
        obtain ⟨vs', now', le, holds', step⟩ := exec_holds ready right holds decoded did
        rw [memory, step]
        exact ⟨vs', now', le, holds', Where.goTo_stands side ..⟩
      cases instr with
      | branch c a b offset =>
        obtain ⟨taken, decided, same⟩ := Option.map_eq_some_iff.1 run
        cases same
        have := Paths.decided_holds holds.rows (holds.own.holds.place now.mem) decided
        refine ⟨vs, now, List.prefix_rfl, holds, ?_⟩
        dsimp only
        rw [← this]
        cases taken <;> exact Where.goTo_stands side ..
      | jump offset => cases run; exact ⟨vs, now, List.prefix_rfl, holds, Where.goTo_stands side ..⟩
      | ret =>
        dsimp only at run ⊢
        rw [Sat.ready_eq] at run
        obtain ⟨w1, come, same⟩ := Option.map_eq_some_iff.1 run
        cases same
        exact ⟨vs, now, List.prefix_rfl, holds, Where.comeBack_stands holds.rows (holds.own.holds.reg 1#5) come⟩
      | reg | imm | lui | load | store => exact plain run

/-- From the first point the run gets to the second one. -/
inductive Arrives (side : Side) : Point → Point → Prop
  | here {p : Point} : Arrives side p p
  | next {pc : Word} {back : List Word} {s : RV32.State} {p : Point} (rest : Arrives side (side.next pc back s) p) :
      Arrives side (.at pc back s) p

theorem Arrives.stops {side : Side} {p x y : Point} (gets : Arrives side p x) (stops : side.Stops x y) : side.Stops p y := by
  induction gets with
  | here => exact stops
  | next _ ih => exact .next (ih stops)

/-- A followed run gets to where the real one does. -/
theorem Two.run_holds {side : Side} {w w' : Where} {p : Point} (memory : side.memory = f.regions s₀.regs)
    (ready : f.Ready S s₀.regs) (right : f.Ready T t₀.regs) {n : Nat} (holds : t.Holds f S T s₀ t₀ vs now wait) (stands : w.Stands vs now p)
    (run : t.run f side.code side.named n w = some (w', t')) :
    ∃ vs' now' x, vs <+: vs' ∧ t'.Holds f S T s₀ t₀ vs' now' wait ∧ w'.Stands vs' now' x ∧ Arrives side p x := by
  induction n generalizing t vs now w p with
  | zero => cases run
  | succ n ih =>
    cases stands with
    | «at» =>
      unfold Two.run at run
      rw [readyWord_eq, Paths.ready_eq] at run
      split at run
      · rename_i w1 t1 step
        obtain ⟨vs1, now1, le1, holds1, stands1⟩ := next_holds memory ready right holds step
        obtain ⟨vs', now', x, le, holds', stands', gets⟩ := ih holds1 stands1 run
        exact ⟨vs', now', x, le1.trans le, holds', stands', .next gets⟩
      · cases run; exact ⟨vs, now, _, List.prefix_rfl, holds, .at, .here⟩
    | call => cases run; exact ⟨vs, now, _, List.prefix_rfl, holds, .call, .here⟩
    | exit hz => cases run; exact ⟨vs, now, _, List.prefix_rfl, holds, .exit hz, .here⟩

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
      split at run
      rotate_left
      · cases run; exact ⟨vs, List.prefix_rfl, filled⟩
      rename_i w1 t1 step
      suffices h : ∃ vs1, vs <+: vs1 ∧ t1.Filled vs1 from by
        obtain ⟨vs1, le1, filled1⟩ := h
        obtain ⟨vs', le, filled'⟩ := ih filled1 run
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
          | branch c a b offset =>
            obtain ⟨taken, _, same⟩ := Option.map_eq_some_iff.1 step
            cases same
            exact ⟨vs, List.prefix_rfl, filled⟩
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
