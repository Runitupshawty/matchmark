/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallDemand

/-!
# The memory at a call

A called function can see the parts of memory that its description names, and all memory outside of the two stacks.
This file finds the parts on both sides, says which rows have to hold the same so that the function sees the same
bytes, and which bytes are known after the call.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-- How far the stack pointer is below its first value. -/
def Half.depth (h : Half) (f : Function) (s : Paths) : Option Nat :=
  (h.key f s 2#5 0#32).bind fun k => ready ((4294967296 - k % 4294967296) % 4294967296) fun d =>
    bif (k / 4294967296).beq 2 && (d % 16).beq 0 && d.ble f.stack then some d else none

/-- A part of memory that a called function gets. -/
structure Spot extends Tie where
  use : Use

/--
Where a part of a called function is on both sides, which are `d` and `d'` bytes below their first stack pointers. It is
in both frames, or it is one place in the memory that the compared function gets.
-/
def Two.spot (f : Function) (t : Two) (d d' : Nat) (p : Calls.Memory) : Option Spot :=
  (t.own.key f t.rows p.reg p.offset).bind fun k => (t.other.key f t.rows p.reg p.offset).bind fun k' =>
    ready k fun k => ready k' fun k' =>
      bif (inFrame d k p.size && inFrame d' k' p.size) ||
          (k.beq k' && (!p.reg.toNat.beq 2 || (k / 4294967296).beq 2) &&
            f.memory.any fun q => inPart q k p.size && (!p.use.writes || q.use.writes)) then
        some ⟨⟨k, k', p.size⟩, p.use⟩
      else none

def Two.spots (f : Function) (t : Two) (d d' : Nat) : List Calls.Memory → Option (List Spot)
  | [] => some []
  | p :: ps => (t.spot f d d' p).bind fun x => (t.spots f d d' ps).map (x :: ·)

/-- Whether the two parts share the same bytes on both sides, or none. -/
def Spot.fits (f : Function) (x y : Spot) : Bool :=
  (x.own + y.other).beq (x.other + y.own) ||
    (separate f x.own x.size y.own y.size && separate f x.other x.size y.other y.size)

/-! ## What has to be the same -/

/-- Whether these `n` bytes of one side are known to be those of the other side, and none of them has a cell. -/
def Two.tied (f : Function) (t : Two) (k k' n : Nat) : Bool :=
  t.own.clear f k n && t.other.clear f k' n && t.ties.any fun tie =>
    (tie.own / 4294967296).beq (k / 4294967296) && (tie.other / 4294967296).beq (k' / 4294967296) &&
      (keyFrom tie.own k).beq (keyFrom tie.other k') && (keyFrom tie.own k + n).ble tie.size

/-- The rows of the bytes at these distances from two keys. For a byte that is the same anyway it is one row twice. -/
def Two.bytes (f : Function) (t : Two) (k k' : Nat) : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | j :: js =>
    (match t.own.cell (keyPlus k j), t.other.cell (keyPlus k' j) with
      | some z, some z' => some (z, z')
      | _, _ => bif t.tied f (keyPlus k j) (keyPlus k' j) 1 then some (0, 0) else none).bind fun goal =>
        (t.bytes f k k' js).map (goal :: ·)

/-- The pairs of rows that have to hold the same if all these bytes are to be the same on both sides. -/
def Two.agree (f : Function) (t : Two) : List Tie → Option (List (Nat × Nat))
  | [] => some []
  | ⟨k, k', n⟩ :: rest =>
    (bif t.tied f k k' n then some [] else t.bytes f k k' (List.range n)).bind fun goals =>
      (t.agree f rest).map (goals ++ ·)

/-- The same for all bytes with cells that are perhaps outside of the stacks. -/
def Two.loose (t : Two) : List (Nat × Option Nat) → Option (List (Nat × Nat))
  | [] => some []
  | c :: cs =>
    bif (c.1 / 4294967296).beq 2 then t.loose cs
    else match t.own.cell c.1, t.other.cell c.1 with
      | some z, some z' => (t.loose cs).map ((z, z') :: ·)
      | _, _ => none

/-- The same for the memory outside of the stacks and for these bytes. -/
def Two.needs (f : Function) (t : Two) (ranges : List Tie) : Option (List (Nat × Nat)) :=
  bif t.other.cells.all fun c => (c.1 / 4294967296).beq 2 || (t.own.cell c.1).isSome then
    (t.agree f ranges).bind fun goals => (t.loose t.own.cells).map (goals ++ ·)
  else none

/-! ## What is known after a call -/

/-- Whether these bytes are in the stack of those who call a function `d` bytes below the first stack pointer. -/
def stays (f : Function) (d k n : Nat) : Bool :=
  inFrame d k n || ((k / 4294967296).beq 2 && f.memory.any fun p => inPart p k n)

/-- Whether the call leaves these bytes as they were. The list has the bytes to which the function writes. -/
def lasts (f : Function) (d : Nat) (writes : List (Nat × Nat)) (k n : Nat) : Bool :=
  stays f d k n && writes.all fun w => separate f w.1 w.2 k n

/-- Only what the call leaves as it was stays known. -/
def Half.after (h : Half) (f : Function) (d : Nat) (writes : List (Nat × Nat)) : Half :=
  { h with cells := h.cells.filter fun c => lasts f d writes c.1 1 }

/-- Whether bytes that were the same on both sides still are, as long as they have no cells. -/
def Half.keeps (h : Half) (f : Function) (d : Nat) (writes : List (Nat × Nat)) (k n : Nat) : Bool :=
  lasts f d writes k n && h.cells.all fun c => lasts f d writes c.1 1 || separate f k n c.1 1

/-- Both sides after a call that gets these parts, before the registers get new rows. -/
def Two.after (f : Function) (t : Two) (d d' : Nat) (xs : List Spot) : Two :=
  let left := (xs.filter (·.use.writes)).map fun x => (x.own, x.size)
  let right := (xs.filter (·.use.writes)).map fun x => (x.other, x.size)
  { own := t.own.after f d left
    other := t.other.after f d' right
    rows := t.rows
    ties := (xs.filter fun x => x.use ≠ .scratch).map (·.toTie) ++ t.ties.filter fun tie =>
      t.own.keeps f d left tie.own tie.size && t.other.keeps f d' right tie.other tie.size }

/-! ## What is true at a call -/

variable {f g : Function} {S T : Stack} {s₀ t₀ now wait s' : RV32.State} {vs : List Word} {t : Two} {h : Half}
  {s : Paths} {d d' k k' n : Nat}

theorem some_of_bif {α : Type} {b : Bool} {x y : α} (h : (bif b then some x else none) = some y) :
    b = true ∧ x = y := (of_bif h).imp_right Option.some.inj

theorem Half.depth_holds (sound : s.Sound vs anywhere) (own : h.At f S s₀ vs now)
    (room : f.stack ≤ (read s₀.regs 2#5).toNat) (hd : h.depth f s = some d) :
    (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat ∧ d % 16 = 0 ∧ d ≤ f.stack := by
  obtain ⟨k, hk, hd⟩ := Option.bind_eq_some_iff.1 hd
  rw [Sat.ready_eq] at hd
  obtain ⟨ok, rfl⟩ := some_of_bif hd
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨reg, whole⟩, small⟩ := ok
  have reg := Nat.eq_of_beq_eq_true reg
  have address := Half.key_holds sound own hk
  rw [BitVec.add_zero, keyAddress, reg] at address
  have address := congrArg BitVec.toNat address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at address
  have : (read s₀.regs 2#5).toNat < 2 ^ 32 := (read s₀.regs 2#5).isLt
  refine ⟨?_, Nat.eq_of_beq_eq_true whole, small⟩
  rw [← address]
  change ((read s₀.regs 2#5).toNat + _) % _ + _ = _
  omega

theorem inFrame_more {stack : Nat} (frame : inFrame d k n = true) (more : d ≤ stack) : inFrame stack k n = true := by
  simp only [inFrame, Bool.and_eq_true, Nat.ble_eq] at *
  exact ⟨⟨frame.1.1, by omega⟩, frame.2⟩

/-- The bytes at this key are memory that a called function may get for this use, on one side. -/
def Lies (f : Function) (d k n : Nat) (use : Use) (reg : Reg) : Prop :=
  inFrame d k n = true ∨ (reg = 2#5 → k / 4294967296 = 2) ∧
    ∃ q ∈ f.memory, inPart q k n = true ∧ (use ≠ .read → q.use ≠ .read)

theorem Lies.here {use : Use} {reg : Reg} (lies : Lies f d k n use reg) (small : d ≤ f.stack) : Here f k n :=
  lies.imp (inFrame_more · small) fun ⟨_, q, hq, inside, _⟩ => ⟨q, hq, inside⟩

/-- A byte in the frame above the stack pointer of a called function -/
theorem frame_above {j : Nat} (ready : f.Ready S s₀.regs) (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat)
    (small : d ≤ f.stack) (frame : inFrame d k n = true) (hj : j < n) :
    S.Has (keyAddress s₀.regs k + .ofNat 32 j) ∧ ¬ S.Free now.regs (keyAddress s₀.regs k + .ofNat 32 j) := by
  refine ⟨(frame_free ready (inFrame_more frame small) hj).1, fun free => ?_⟩
  obtain ⟨_, low, high, address⟩ := frame_address (r := s₀.regs) frame (by omega)
  have address := address (by omega)
  have := (read s₀.regs 2#5).isLt
  have total : (keyAddress s₀.regs k + .ofNat 32 j).toNat = (keyAddress s₀.regs k).toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have := free.2
  omega

/-- What is free for a called function was free for the one that calls it. -/
theorem free_more {a : Word} (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat)
    (free : S.Free now.regs a) : S.Free s₀.regs a := ⟨free.1, by have := free.2; omega⟩

/-- A part of the memory that is counted from the stack pointer is in the stack. -/
theorem part_stack {q : Calls.Memory} {j : Nat} (ready : f.Ready S s₀.regs) (hq : q ∈ f.memory)
    (inside : inPart q k n = true) (sp : k / 4294967296 = 2) (hj : j < n) :
    S.Has (keyAddress s₀.regs k + .ofNat 32 j) := by
  refine ready.arguments q hq (BitVec.eq_of_toNat_eq ?_) _ (inPart_has inside hj)
  exact (within_iff.1 inside).1.symm.trans sp

theorem Lies.allowed {use : Use} {reg : Reg} {j : Nat} (lies : Lies f d k n use reg) (ready : f.Ready S s₀.regs)
    (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat) (small : d ≤ f.stack) (hj : j < n) :
    ¬ S.Free now.regs (keyAddress s₀.regs k + .ofNat 32 j) ∧
      (reg = 2#5 → S.Has (keyAddress s₀.regs k + .ofNat 32 j)) := by
  rcases lies with frame | ⟨sp, q, hq, inside, _⟩
  · have := frame_above ready depth small frame hj
    exact ⟨this.2, fun _ => this.1⟩
  · exact ⟨fun free => part_free ready hq inside hj (free_more depth free),
      fun h => part_stack ready hq inside (sp h) hj⟩

theorem stays_holds {j : Nat} (ready : f.Ready S s₀.regs)
    (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat) (small : d ≤ f.stack)
    (h : stays f d k n = true) (hj : j < n) :
    S.Has (keyAddress s₀.regs k + .ofNat 32 j) ∧ ¬ S.Free now.regs (keyAddress s₀.regs k + .ofNat 32 j) := by
  rcases Bool.or_eq_true_iff.1 h with frame | part
  · exact frame_above ready depth small frame hj
  · obtain ⟨sp, any⟩ := Bool.and_eq_true_iff.1 part
    obtain ⟨q, hq, inside⟩ := List.any_eq_true.1 any
    exact ⟨part_stack ready hq inside (Nat.eq_of_beq_eq_true sp) hj,
      fun free => part_free ready hq inside hj (free_more depth free)⟩

theorem stays_here (small : d ≤ f.stack) (h : stays f d k n = true) : Here f k n := by
  rcases Bool.or_eq_true_iff.1 h with frame | part
  · exact .inl (inFrame_more frame small)
  · obtain ⟨q, hq, inside⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 part).2
    exact .inr ⟨q, hq, inside⟩

/-- Each part of a called function begins at one of the keys, and those that it writes to are in the list. -/
structure Parts (f g : Function) (s₀ now : RV32.State) (d : Nat) (writes : List (Nat × Nat)) : Prop where
  parts : ∀ p ∈ g.memory, ∃ k, (p.region now.regs).base = keyAddress s₀.regs k ∧ Lies f d k p.size p.use p.reg ∧
    (p.use ≠ .read → (k, p.size) ∈ writes)
  here : ∀ w ∈ writes, Here f w.1 w.2

theorem Parts.ready_below {writes : List (Nat × Nat)} (parts : Parts f g s₀ now d writes) (ready : f.Ready S s₀.regs)
    (conditions : ∀ cond ∈ g.assume, cond.Holds now.regs)
    (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat) (whole : d % 16 = 0)
    (small : d + g.stack ≤ f.stack) : g.Ready S now.regs := by
  have aligned := ready.aligned
  have room := ready.room
  have inside := ready.inside
  have each {p : Calls.Memory} (hp : p ∈ g.memory) {a : Word} (has : (p.region now.regs).Has a 1) :
      ¬ S.Free now.regs a ∧ (p.reg = 2#5 → S.Has a) := by
    obtain ⟨k, base, lies, _⟩ := parts.parts p hp
    obtain ⟨j, hj, rfl⟩ := has_byte has
    rw [base]
    exact lies.allowed ready depth (by omega) hj
  exact ⟨by omega, by omega, by omega, fun p hp a has => (each hp has).1, fun p hp sp a has => (each hp has).2 sp,
    conditions⟩

/-- The bytes that last are the same after the call. -/
theorem Parts.lasts_holds {writes : List (Nat × Nat)} {j : Nat} (parts : Parts f g s₀ now d writes)
    (ready : f.Ready S s₀.regs) (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat)
    (small : d ≤ f.stack) (keeps : g.Keeps S now s') (h : lasts f d writes k n = true) (hj : j < n) :
    s'.mem (keyAddress s₀.regs k + .ofNat 32 j) = now.mem (keyAddress s₀.regs k + .ofNat 32 j) := by
  obtain ⟨stay, apart⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨has, free⟩ := stays_holds ready depth small stay hj
  refine keeps.bytes _ has free fun p hp has => ?_
  apply Decidable.byContradiction
  intro use
  obtain ⟨k', base, _, mem⟩ := parts.parts p hp
  obtain ⟨j', hj', same⟩ := has_byte has
  rw [base] at same
  exact separate_holds ready (parts.here _ (mem use)) (stays_here small stay)
    (List.all_eq_true.1 apart _ (mem use)) hj' hj same.symm

/-- The stack of the caller is as it was, except for the parts that the compared function may write to. -/
theorem Parts.saved {writes : List (Nat × Nat)} {a : Word} (parts : Parts f g s₀ now d writes)
    (ready : f.Ready S s₀.regs) (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat)
    (small : d ≤ f.stack) (keeps : g.Keeps S now s') (has : S.Has a) (free : ¬ S.Free s₀.regs a)
    (only : ∀ p ∈ f.memory, (p.region s₀.regs).Has a 1 → p.use = .read) : s'.mem a = now.mem a := by
  refine keeps.bytes a has (fun h => free (free_more depth h)) fun p hp has => ?_
  apply Decidable.byContradiction
  intro use
  obtain ⟨k, base, lies, _⟩ := parts.parts p hp
  obtain ⟨j, hj, rfl⟩ := has_byte has
  rw [base] at *
  rcases lies with frame | ⟨_, q, hq, inside, writes⟩
  · exact free (frame_free ready (inFrame_more frame small) hj).2
  · exact writes use (only q hq (inPart_has inside hj))

/-! ### The parts on both sides -/

/-- What `spot` finds. -/
structure Spot.Holds (f : Function) (s₀ t₀ now wait : RV32.State) (d d' : Nat) (p : Calls.Memory) (x : Spot) :
    Prop where
  size : x.size = p.size
  use : x.use = p.use
  own : (p.region now.regs).base = keyAddress s₀.regs x.own
  other : (p.region wait.regs).base = keyAddress t₀.regs x.other
  lies : inFrame d x.own x.size = true ∧ inFrame d' x.other x.size = true ∨
    x.own = x.other ∧ (p.reg = 2#5 → x.own / 4294967296 = 2) ∧
      ∃ q ∈ f.memory, inPart q x.own x.size = true ∧ (x.use ≠ .read → q.use ≠ .read)

theorem Two.spot_holds {p : Calls.Memory} {x : Spot} (holds : t.Holds f S T s₀ t₀ vs now wait)
    (hx : t.spot f d d' p = some x) : x.Holds f s₀ t₀ now wait d d' p := by
  obtain ⟨k, hk, hx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨k', hk', hx⟩ := Option.bind_eq_some_iff.1 hx
  rw [Sat.ready_eq, Sat.ready_eq] at hx
  obtain ⟨ok, rfl⟩ := some_of_bif hx
  refine ⟨rfl, rfl, (Half.key_holds holds.rows holds.own hk).symm, (Half.key_holds holds.rows holds.other hk').symm, ?_⟩
  refine (Bool.or_eq_true_iff.1 ok).imp Bool.and_eq_true_iff.1 fun ok => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨same, sp⟩, q, hq, inside, writes⟩ := ok
  refine ⟨Nat.eq_of_beq_eq_true same, fun reg => ?_, q, hq, inside, fun use => ?_⟩
  · rcases sp with sp | sp
    · rw [reg] at sp; cases sp
    · exact Nat.eq_of_beq_eq_true sp
  · rcases writes with no | yes
    · rw [Use.writes_iff.2 use] at no; cases no
    · exact Use.writes_iff.1 yes

theorem Two.spots_holds {ps : List Calls.Memory} {xs : List Spot} (holds : t.Holds f S T s₀ t₀ vs now wait)
    (hx : t.spots f d d' ps = some xs) :
    (∀ p ∈ ps, ∃ x ∈ xs, x.Holds f s₀ t₀ now wait d d' p) ∧ ∀ x ∈ xs, ∃ p ∈ ps, x.Holds f s₀ t₀ now wait d d' p := by
  induction ps generalizing xs with
  | nil => cases hx; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons p ps ih =>
    obtain ⟨x, one, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨more, rest, rfl⟩ := Option.map_eq_some_iff.1 hx
    have one := spot_holds holds one
    obtain ⟨left, right⟩ := ih rest
    refine ⟨fun q hq => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨x, .head _, one⟩
      · obtain ⟨y, hy, holds⟩ := left q hq
        exact ⟨y, .tail _ hy, holds⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨p, .head _, one⟩
      · obtain ⟨q, hq, holds⟩ := right y hy
        exact ⟨q, .tail _ hq, holds⟩

theorem Spot.Holds.left {p : Calls.Memory} {x : Spot} (h : x.Holds f s₀ t₀ now wait d d' p) :
    Lies f d x.own x.size x.use p.reg := h.lies.imp (·.1) (·.2)

theorem Spot.Holds.right {p : Calls.Memory} {x : Spot} (h : x.Holds f s₀ t₀ now wait d d' p) :
    Lies f d' x.other x.size x.use p.reg := h.lies.imp (·.2) fun ⟨same, rest⟩ => same ▸ rest

/-- Two places in the frames share the same bytes on both sides. -/
theorem frame_shape {x x' y y' m : Nat} {r q : Regs} (hx : inFrame f.stack x n = true)
    (hx' : inFrame f.stack x' n = true) (hy : inFrame f.stack y m = true) (hy' : inFrame f.stack y' m = true)
    (room : f.stack ≤ (read r 2#5).toNat) (room' : f.stack ≤ (read q 2#5).toNat) (fits : x + y' = x' + y) {i j : Nat}
    (hi : i < n) (hj : j < m) : keyAddress r x + .ofNat 32 i = keyAddress r y + .ofNat 32 j ↔
      keyAddress q x' + .ofNat 32 i = keyAddress q y' + .ofNat 32 j := by
  have number {k n i : Nat} {r : Regs} (hk : inFrame f.stack k n = true) (room : f.stack ≤ (read r 2#5).toNat)
      (hi : i < n) : (keyAddress r k + .ofNat 32 i).toNat + 3 * 4294967296 = (read r 2#5).toNat + (k + i) := by
    obtain ⟨reg, low, high, address⟩ := frame_address hk room
    have address := address (by omega)
    have := (read r 2#5).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a := number hx room hi
  have b := number hy room hj
  have c := number hx' room' hi
  have d := number hy' room' hj
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj]
  omega

/-- A byte of a part has the same place in the part on both sides. -/
theorem part_partner {q : Calls.Memory} {j : Nat} {r r' : Regs} (hq : q ∈ f.memory) (inside : inPart q k n = true)
    (hj : j < n) :
    Partners f.memory S T r r' (keyAddress r k + .ofNat 32 j) (keyAddress r' k + .ofNat 32 j) := by
  have small := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (within_iff.1 inside).2
  have address (r : Regs) : keyAddress r k + .ofNat 32 j =
      (q.region r).base + .ofNat 32 (keyFrom q.offset.toNat k + j) := by
    rw [within_address inside, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [address, address]
  exact .part hq small

theorem Spot.Holds.shape {p p' : Calls.Memory} {x y : Spot} (alike : f.Alike S T s₀ t₀)
    (hx : x.Holds f s₀ t₀ now wait d d' p) (hy : y.Holds f s₀ t₀ now wait d d' p') (small : d ≤ f.stack)
    (small' : d' ≤ f.stack) (fits : x.fits f y = true) {i j : Nat} (hi : i < x.size) (hj : j < y.size) :
    keyAddress s₀.regs x.own + .ofNat 32 i = keyAddress s₀.regs y.own + .ofNat 32 j ↔
      keyAddress t₀.regs x.other + .ofNat 32 i = keyAddress t₀.regs y.other + .ofNat 32 j := by
  have left := alike.left
  have right := alike.right
  have room := Nat.le_of_add_left_le left.room
  have room' := Nat.le_of_add_left_le right.room
  have apart {a b : Word} {S : Stack} {r : Regs} (ha : S.Free r a) (hb : ¬ S.Free r b) : a ≠ b := fun same => hb (same ▸ ha)
  rcases hx.lies with ⟨a, a'⟩ | ⟨same, _, q, hq, inside, _⟩ <;> rcases hy.lies with ⟨b, b'⟩ | ⟨same', _, q', hq', inside', _⟩
  · have a := inFrame_more a small
    have a' := inFrame_more a' small'
    have b := inFrame_more b small
    have b' := inFrame_more b' small'
    rcases Bool.or_eq_true_iff.1 fits with same | apart
    · exact frame_shape a a' b b' room room' (Nat.eq_of_beq_eq_true same) hi hj
    · obtain ⟨l, r⟩ := Bool.and_eq_true_iff.1 apart
      exact iff_of_false (separate_holds left (.inl a) (.inl b) l hi hj)
        (separate_holds right (.inl a') (.inl b') r hi hj)
  · exact iff_of_false (apart (frame_free left (inFrame_more a small) hi).2 (part_free left hq' inside' hj))
      (apart (frame_free right (inFrame_more a' small') hi).2 (part_free right hq' (same' ▸ inside') hj))
  · exact iff_of_false (apart (frame_free left (inFrame_more b small) hj).2 (part_free left hq inside hi)).symm
      (apart (frame_free right (inFrame_more b' small') hj).2 (part_free right hq (same ▸ inside) hi)).symm
  · rw [← same, ← same']
    exact alike.shape _ _ _ _ (part_partner hq inside hi) (part_partner hq' inside' hj)

/-! ### The goals -/

/-- The registers from which parts of memory are counted hold the same on both sides, except for the stack pointers. -/
def Shared (f : Function) (r q : Regs) : Prop := ∀ p ∈ f.memory, p.reg ≠ 2#5 → read r p.reg = read q p.reg

theorem Shared.address (known : Shared f s₀.regs t₀.regs) (here : Here f k 1) (other : k / 4294967296 ≠ 2) :
    keyAddress s₀.regs k = keyAddress t₀.regs k := by
  rcases here with frame | ⟨p, hp, inside⟩
  · simp only [inFrame, Bool.and_eq_true] at frame
    exact absurd (Nat.eq_of_beq_eq_true frame.1.1) other
  · have reg := (within_iff.1 inside).1
    rw [keyAddress, keyAddress, reg, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      known p hp fun same => other (reg.trans (congrArg BitVec.toNat same))]

theorem Two.tied_holds {j : Nat} (left : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (holds : t.Holds f S T s₀ t₀ vs now wait) (here : Here f k n) (here' : Here f k' n) (ok : t.tied f k k' n = true)
    (hj : j < n) :
    now.mem (keyAddress s₀.regs k + .ofNat 32 j) = wait.mem (keyAddress t₀.regs k' + .ofNat 32 j) := by
  simp only [Two.tied, Bool.and_eq_true, List.any_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨clear, clear'⟩, tie, mem, ⟨⟨reg, reg'⟩, same⟩, small⟩ := ok
  have free := Half.clear_holds left holds.own.keys here clear hj
  have free' := Half.clear_holds right holds.other.keys here' clear' hj
  have same := Nat.eq_of_beq_eq_true same
  rw [keyAddress_from s₀.regs (Nat.eq_of_beq_eq_true reg), BitVec.add_assoc, ← BitVec.ofNat_add] at free ⊢
  rw [keyAddress_from t₀.regs (Nat.eq_of_beq_eq_true reg'), ← same, BitVec.add_assoc, ← BitVec.ofNat_add] at free' ⊢
  exact holds.same _ _ (.tie mem (by omega)) free free'

/-- Rows that hold the same for a byte on both sides -/
theorem Two.rows_same {z z' : Nat} (holds : t.Holds f S T s₀ t₀ vs now wait) (hz : t.own.cell k = some z)
    (hz' : t.other.cell k' = some z') (met : ∀ v v', Puts vs z v → Puts vs z' v' → v = v') :
    now.mem (keyAddress s₀.regs k) = wait.mem (keyAddress t₀.regs k') := by
  have := met _ _ (holds.own.holds.cell _ _ (Half.cell_mem hz)) (holds.other.holds.cell _ _ (Half.cell_mem hz'))
  have := congrArg (BitVec.setWidth 8) this
  simpa [bytesOf] using this

theorem Two.bytes_holds {js : List Nat} {goals : List (Nat × Nat)} (left : f.Ready S s₀.regs)
    (right : f.Ready T t₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait) (here : Here f k n) (here' : Here f k' n)
    (inside : ∀ j ∈ js, j < n) (run : t.bytes f k k' js = some goals) (met : Met goals vs) :
    ∀ j ∈ js, now.mem (keyAddress s₀.regs k + .ofNat 32 j) = wait.mem (keyAddress t₀.regs k' + .ofNat 32 j) := by
  induction js generalizing goals with
  | nil => exact fun _ h => nomatch h
  | cons i js ih =>
    obtain ⟨goal, one, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨more, rest, rfl⟩ := Option.map_eq_some_iff.1 run
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · have hj := inside j (.head _)
      rw [← keyAddress_plus, ← keyAddress_plus]
      split at one
      · rename_i z z' hz hz'
        cases one
        exact rows_same holds hz hz' (met _ (.head _))
      · obtain ⟨ok, _⟩ := some_of_bif one
        have := tied_holds left right holds (here.plus hj) (here'.plus hj) ok Nat.one_pos
        simpa only [BitVec.add_zero] using this
    · exact ih (fun j hj => inside j (.tail _ hj)) rest (fun g hg => met g (.tail _ hg)) j hj

theorem Two.agree_holds {ranges : List Tie} {goals : List (Nat × Nat)} (left : f.Ready S s₀.regs)
    (right : f.Ready T t₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait)
    (here : ∀ tie ∈ ranges, Here f tie.own tie.size ∧ Here f tie.other tie.size)
    (run : t.agree f ranges = some goals) (met : Met goals vs) : ∀ tie ∈ ranges, ∀ j < tie.size,
      now.mem (keyAddress s₀.regs tie.own + .ofNat 32 j) = wait.mem (keyAddress t₀.regs tie.other + .ofNat 32 j) := by
  induction ranges generalizing goals with
  | nil => exact fun _ h => nomatch h
  | cons first ranges ih =>
    obtain ⟨k, k', n⟩ := first
    obtain ⟨some, one, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨more, rest, rfl⟩ := Option.map_eq_some_iff.1 run
    intro tie hit j hj
    rcases List.mem_cons.1 hit with rfl | hit
    · obtain ⟨here, here'⟩ := here _ (.head _)
      cases ok : t.tied f k k' n <;> rw [ok] at one
      · exact bytes_holds left right holds here here' (fun j hj => List.mem_range.1 hj) one
          (fun g hg => met g (List.mem_append_left _ hg)) j (List.mem_range.2 hj)
      · exact tied_holds left right holds here here' ok hj
    · exact ih (fun tie h => here tie (.tail _ h)) rest (fun g hg => met g (List.mem_append_right _ hg)) tie hit j hj

theorem Two.loose_holds {cells : List (Nat × Option Nat)} {goals : List (Nat × Nat)}
    (holds : t.Holds f S T s₀ t₀ vs now wait) (run : t.loose cells = some goals) (met : Met goals vs) :
    ∀ c ∈ cells, c.1 / 4294967296 ≠ 2 → now.mem (keyAddress s₀.regs c.1) = wait.mem (keyAddress t₀.regs c.1) := by
  induction cells generalizing goals with
  | nil => exact fun _ h => nomatch h
  | cons c cells ih =>
    unfold Two.loose at run
    intro c' hc other
    cases sp : (c.1 / 4294967296).beq 2 <;> rw [sp] at run
    · rw [Bool.cond_false] at run
      split at run
      · rename_i z z' hz hz'
        obtain ⟨more, rest, rfl⟩ := Option.map_eq_some_iff.1 run
        rcases List.mem_cons.1 hc with rfl | hc
        · exact rows_same holds hz hz' (met _ (.head _))
        · exact ih rest (fun g hg => met g (.tail _ hg)) c' hc other
      · cases run
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd (Nat.eq_of_beq_eq_true sp) other
      · exact ih run met c' hc other

/-- If the goals are met, the ranges hold the same bytes, and all memory outside of the stacks is the same. -/
theorem Two.needs_holds {ranges : List Tie} {goals : List (Nat × Nat)} (left : f.Ready S s₀.regs)
    (right : f.Ready T t₀.regs) (known : Shared f s₀.regs t₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait)
    (here : ∀ tie ∈ ranges, Here f tie.own tie.size ∧ Here f tie.other tie.size)
    (run : t.needs f ranges = some goals) (met : Met goals vs) :
    (∀ tie ∈ ranges, ∀ j < tie.size,
      now.mem (keyAddress s₀.regs tie.own + .ofNat 32 j) = wait.mem (keyAddress t₀.regs tie.other + .ofNat 32 j)) ∧
      ∀ a, ¬ S.Has a → ¬ T.Has a → now.mem a = wait.mem a := by
  obtain ⟨all, run⟩ := of_bif run
  obtain ⟨some, one, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨more, rest, rfl⟩ := Option.map_eq_some_iff.1 run
  refine ⟨agree_holds left right holds here one fun g hg => met g (List.mem_append_left _ hg), fun a l r => ?_⟩
  have loose := loose_holds holds rest fun g hg => met g (List.mem_append_right _ hg)
  -- a byte of a key that is counted from the stack pointer is in the stack
  have outside {S : Stack} {r : Regs} {c : Nat} (ready : f.Ready S r) (here : Here f c 1) (out : ¬ S.Has (keyAddress r c)) :
      c / 4294967296 ≠ 2 := fun sp => out (by
    rw [← BitVec.add_zero (keyAddress r c)]
    rcases here with frame | ⟨q, hq, inside⟩
    · exact (frame_free ready frame Nat.one_pos).1
    · refine ready.arguments q hq (BitVec.eq_of_toNat_eq ?_) _ (inPart_has inside Nat.one_pos)
      exact (within_iff.1 inside).1.symm.trans sp)
  have own (c : Nat × Option Nat) (mem : c ∈ t.own.cells) (here : a = keyAddress s₀.regs c.1) : now.mem a = wait.mem a := by
    have other := outside left (holds.own.keys c mem) (here ▸ l)
    have := loose c mem other
    rwa [← known.address (holds.own.keys c mem) other, ← here] at this
  by_cases free : t.own.Free s₀.regs a
  · by_cases free' : t.other.Free t₀.regs a
    · exact holds.same a a (.outside l r) free free'
    · simp only [Half.Free, Classical.not_forall, Decidable.not_not] at free'
      obtain ⟨c, mem, here⟩ := free'
      have other := outside right (holds.other.keys c mem) (here ▸ r)
      rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 all c mem) with sp | row
      · exact absurd (Nat.eq_of_beq_eq_true sp) other
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 row
        exact own _ (Half.cell_mem hz) (here.trans (known.address (holds.other.keys c mem) other).symm)
  · simp only [Half.Free, Classical.not_forall, Decidable.not_not] at free
    obtain ⟨c, mem, here⟩ := free
    exact own c mem here

/-! ### After the call -/

theorem Half.after_mem {writes : List (Nat × Nat)} {c : Nat × Option Nat} (mem : c ∈ (h.after f d writes).cells) :
    c ∈ h.cells ∧ lasts f d writes c.1 1 = true := List.mem_filter.1 mem

/-- A byte of a kept range that has no cell after the call had none before it. -/
theorem Half.keeps_free {writes : List (Nat × Nat)} {j : Nat} (ready : f.Ready S s₀.regs)
    (keys : ∀ c ∈ h.cells, Here f c.1 1) (small : d ≤ f.stack) (ok : h.keeps f d writes k n = true) (hj : j < n)
    (free : (h.after f d writes).Free s₀.regs (keyAddress s₀.regs k + .ofNat 32 j)) :
    h.Free s₀.regs (keyAddress s₀.regs k + .ofNat 32 j) := fun c mem => by
  obtain ⟨last, all⟩ := Bool.and_eq_true_iff.1 ok
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 all c mem) with stay | apart
  · exact free c (List.mem_filter.2 ⟨mem, stay⟩)
  · have := separate_holds ready (stays_here small (Bool.and_eq_true_iff.1 last).1) (keys c mem) apart hj Nat.one_pos
    rwa [BitVec.add_zero] at this

variable {xs : List Spot}

/-- The parts, as one side sees them -/
theorem parts_of_spots {writes : List (Nat × Nat)} {key : Spot → Nat} (small : d ≤ f.stack)
    (found : ∀ p ∈ g.memory, ∃ x ∈ xs, x.size = p.size ∧ x.use = p.use ∧
      (p.region now.regs).base = keyAddress s₀.regs (key x) ∧ Lies f d (key x) x.size x.use p.reg)
    (each : ∀ x ∈ xs, ∃ reg, Lies f d (key x) x.size x.use reg)
    (list : writes = (xs.filter (·.use.writes)).map fun x => (key x, x.size)) : Parts f g s₀ now d writes := by
  subst list
  refine ⟨fun p hp => ?_, fun w hw => ?_⟩
  · obtain ⟨x, mem, size, use, base, lies⟩ := found p hp
    refine ⟨key x, base, size ▸ use ▸ lies, fun writes => ?_⟩
    rw [← size]
    exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mem, Use.writes_iff.2 (use ▸ writes)⟩, rfl⟩
  · obtain ⟨x, mem, rfl⟩ := List.mem_map.1 hw
    obtain ⟨_, lies⟩ := each x (List.mem_filter.1 mem).1
    exact lies.here small

/-- What `spots` finds, and what is true of it at a call that the walk accepts. -/
structure Two.Found (f g : Function) (s₀ t₀ now wait : RV32.State) (d d' : Nat) (xs : List Spot) : Prop where
  spots : ∀ p ∈ g.memory, ∃ x ∈ xs, x.Holds f s₀ t₀ now wait d d' p
  parts : ∀ x ∈ xs, ∃ p ∈ g.memory, x.Holds f s₀ t₀ now wait d d' p
  depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat
  depth' : (read wait.regs 2#5).toNat + d' = (read t₀.regs 2#5).toNat
  small : d + g.stack ≤ f.stack
  small' : d' + g.stack ≤ f.stack

theorem Two.Found.left (found : Two.Found f g s₀ t₀ now wait d d' xs) :
    Parts f g s₀ now d ((xs.filter (·.use.writes)).map fun x => (x.own, x.size)) := by
  have := found.small
  refine parts_of_spots (key := fun x => x.own) (by omega) (fun p hp => ?_) (fun x hx => ?_) rfl
  · obtain ⟨x, mem, holds⟩ := found.spots p hp
    exact ⟨x, mem, holds.size, holds.use, holds.own, holds.left⟩
  · obtain ⟨p, _, holds⟩ := found.parts x hx
    exact ⟨p.reg, holds.left⟩

theorem Two.Found.right (found : Two.Found f g s₀ t₀ now wait d d' xs) :
    Parts f g t₀ wait d' ((xs.filter (·.use.writes)).map fun x => (x.other, x.size)) := by
  have := found.small'
  refine parts_of_spots (key := fun x => x.other) (by omega) (fun p hp => ?_) (fun x hx => ?_) rfl
  · obtain ⟨x, mem, holds⟩ := found.spots p hp
    exact ⟨x, mem, holds.size, holds.use, holds.other, holds.right⟩
  · obtain ⟨p, _, holds⟩ := found.parts x hx
    exact ⟨p.reg, holds.right⟩

theorem Two.Found.here (found : Two.Found f g s₀ t₀ now wait d d' xs) {x : Spot} (hx : x ∈ xs) :
    Here f x.own x.size ∧ Here f x.other x.size := by
  obtain ⟨p, _, holds⟩ := found.parts x hx
  exact ⟨holds.left.here (Nat.le_of_add_right_le found.small), holds.right.here (Nat.le_of_add_right_le found.small')⟩

/-- The called function cannot tell the two sides apart. -/
theorem Two.Found.alike (found : Two.Found f g s₀ t₀ now wait d d' xs) (alike : f.Alike S T s₀ t₀)
    (whole : d % 16 = 0) (whole' : d' % 16 = 0)
    (left : ∀ cond ∈ g.assume, cond.Holds now.regs) (right : ∀ cond ∈ g.assume, cond.Holds wait.regs)
    (registers : ∀ i, i ∈ g.args ∨ i ∈ g.mayRead ∨ i = 3#5 ∨ i = 4#5 → read now.regs i = read wait.regs i)
    (fits : ∀ x ∈ xs, ∀ y ∈ xs, x.fits f y = true)
    (same : ∀ x ∈ xs, x.use ≠ .fill → ∀ j < x.size,
      now.mem (keyAddress s₀.regs x.own + .ofNat 32 j) = wait.mem (keyAddress t₀.regs x.other + .ofNat 32 j))
    (outside : ∀ a, ¬ S.Has a → ¬ T.Has a → now.mem a = wait.mem a) : g.Alike S T now wait := by
  have small := Nat.le_of_add_right_le found.small
  have small' := Nat.le_of_add_right_le found.small'
  -- a part is outside of both stacks on both sides, or it is in memory that the caller of `f` gives
  have apart {p : Calls.Memory} {x : Spot} (hx : x.Holds f s₀ t₀ now wait d d' p) {j : Nat} (hj : j < x.size) {a : Word}
      (l : ¬ S.Has a) (r : ¬ T.Has a) :
      keyAddress s₀.regs x.own + .ofNat 32 j = a ↔ keyAddress t₀.regs x.other + .ofNat 32 j = a := by
    rcases hx.lies with ⟨frame, frame'⟩ | ⟨same, _, q, hq, inside, _⟩
    · exact iff_of_false (fun h => l (h ▸ (frame_free alike.left (inFrame_more frame small) hj).1))
        (fun h => r (h ▸ (frame_free alike.right (inFrame_more frame' small') hj).1))
    · rw [← same]
      exact alike.shape _ _ a a (part_partner hq inside hj) (.outside l r)
  refine ⟨found.left.ready_below alike.left left found.depth whole found.small,
    found.right.ready_below alike.right right found.depth' whole' found.small', registers, fun a b hab => ?_,
    fun a b a' b' hab hab' => ?_⟩
  · cases hab with
    | @part p hp n hn =>
      obtain ⟨hp, use⟩ := List.mem_filter.1 hp
      obtain ⟨x, mem, holds⟩ := found.spots p hp
      rw [holds.own, holds.other]
      exact same x mem (holds.use ▸ of_decide_eq_true use) n (holds.size ▸ hn)
    | outside l r => exact outside a l r
  · cases hab with
    | @part p hp n hn =>
      obtain ⟨x, mem, holds⟩ := found.spots p hp
      rw [holds.own, holds.other]
      have hn : n < x.size := holds.size ▸ hn
      cases hab' with
      | @part p' hp' n' hn' =>
        obtain ⟨y, mem', holds'⟩ := found.spots p' hp'
        rw [holds'.own, holds'.other]
        exact holds.shape alike holds' small small' (fits x mem y mem') hn (holds'.size ▸ hn')
      | outside l r => exact apart holds hn l r
    | outside l r =>
      cases hab' with
      | @part p' hp' n' hn' =>
        obtain ⟨y, mem', holds'⟩ := found.spots p' hp'
        rw [holds'.own, holds'.other]
        exact eq_comm.trans ((apart holds' (holds'.size ▸ hn') l r).trans eq_comm)
      | outside => exact Iff.rfl

/-- One side after the call, with its old rows -/
theorem Parts.after_holds {writes : List (Nat × Nat)} (parts : Parts f g s₀ now d writes)
    (ready : f.Ready S s₀.regs) (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat)
    (small : d ≤ f.stack) (keeps : g.Keeps S now s') (own : h.At f S s₀ vs now) :
    (h.after f d writes).Holds vs now.regs (bytesOf s₀.regs s'.mem) := by
  refine ⟨own.holds.reg, fun k z mem => ?_⟩
  obtain ⟨old, last⟩ := Half.after_mem mem
  have := parts.lasts_holds ready depth small keeps last Nat.one_pos
  rw [BitVec.add_zero] at this
  rw [bytesOf, this]
  exact own.holds.cell k z old

/-- Bytes without cells are the same on both sides after the call if the ties say so. -/
theorem Two.Found.same {t'' : RV32.State} (found : Two.Found f g s₀ t₀ now wait d d' xs) (left : f.Ready S s₀.regs)
    (right : f.Ready T t₀.regs) (holds : t.Holds f S T s₀ t₀ vs now wait)
    (answers : g.Answers S T now wait s' t'') {a b : Word}
    (tied : Tied S T s₀.regs t₀.regs (t.after f d d' xs).ties a b) (free : (t.after f d d' xs).own.Free s₀.regs a)
    (free' : (t.after f d d' xs).other.Free t₀.regs b) : s'.mem a = t''.mem b := by
  have small := Nat.le_of_add_right_le found.small
  have small' := Nat.le_of_add_right_le found.small'
  cases tied with
  | outside l r => exact answers.bytes a a (.outside l r)
  | @tie tie mem j hj =>
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨x, inside, rfl⟩ := List.mem_map.1 mem
      obtain ⟨mem, use⟩ := List.mem_filter.1 inside
      obtain ⟨p, hp, part⟩ := found.parts x mem
      rw [← part.own, ← part.other]
      exact answers.bytes _ _ (.part (List.mem_filter.2 ⟨hp, part.use ▸ use⟩) (part.size ▸ hj))
    · obtain ⟨mem, keeps⟩ := List.mem_filter.1 mem
      obtain ⟨keeps, keeps'⟩ := Bool.and_eq_true_iff.1 keeps
      rw [found.left.lasts_holds left found.depth small answers.left (Bool.and_eq_true_iff.1 keeps).1 hj,
        found.right.lasts_holds right found.depth' small' answers.right (Bool.and_eq_true_iff.1 keeps').1 hj]
      exact holds.same _ _ (.tie mem hj) (Half.keeps_free left holds.own.keys small keeps hj free)
        (Half.keeps_free right holds.other.keys small' keeps' hj free')

theorem Two.Found.tied (found : Two.Found f g s₀ t₀ now wait d d' xs) (holds : t.Holds f S T s₀ t₀ vs now wait) :
    ∀ tie ∈ (t.after f d d' xs).ties, Here f tie.own tie.size ∧ Here f tie.other tie.size := fun tie mem => by
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨x, inside, rfl⟩ := List.mem_map.1 mem
    exact found.here (List.mem_filter.1 inside).1
  · exact holds.tied tie (List.mem_filter.1 mem).1

end Matchmark.Prove.Sat
