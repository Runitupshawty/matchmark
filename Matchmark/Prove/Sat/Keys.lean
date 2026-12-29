/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls
import Matchmark.Prove.CallCheck
import Matchmark.Prove.Sat.Half

/-!
# The memory of a function with calls

The code of the compared function may use the highest bytes below the stack pointer, its frame, and the parts of
memory that its caller gives it. This file says by keys (`Matchmark/Prove/Sat/Half.lean`) which bytes these are, when
the code may load or store them, and when two ranges of them share no byte.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-! ## Ranges of keys -/

/-- Whether these `n` bytes are in the highest `stack` bytes below the first value of the stack pointer. -/
def inFrame (stack k n : Nat) : Bool :=
  (k / 4294967296).beq 2 && (4294967296 - stack).ble (k % 4294967296) && (k % 4294967296 + n).ble 4294967296

/-- The keys of `n` bytes that follow each other. -/
def keysFrom (k n : Nat) : List Nat := (List.range n).map (k + ·)

/-- The key of the byte that is `j` behind the one with key `k`. The number behind the register wraps around. -/
def keyPlus (k j : Nat) : Nat := k / 4294967296 * 4294967296 + (k % 4294967296 + j) % 4294967296

/-- How far the byte with key `k'` is behind the one with key `k`, if both are counted from the same register -/
def keyFrom (k k' : Nat) : Nat := (k' + 4294967296 - k % 4294967296) % 4294967296

/-- Whether these `n` bytes are among the `size` bytes that begin at this register plus `offset`. -/
def within (reg : Reg) (offset : Word) (size k n : Nat) : Bool :=
  (k / 4294967296).beq reg.toNat && (keyFrom offset.toNat k + n).ble size

/-- Whether these `n` bytes are in the part. -/
def inPart (p : Memory) (k n : Nat) : Bool := within p.reg p.offset p.size k n

/-- Whether a function with this use of a part may change it. -/
def _root_.Matchmark.Calls.Use.writes : Use → Bool
  | .read => false
  | _ => true

/-- Whether a condition says that the first range has no byte of the second one. -/
def saysApart (k n k' n' : Nat) : Cond → Bool
  | .apart a b =>
    (within a.reg a.offset a.size k n && within b.reg b.offset b.size k' n') ||
      (within b.reg b.offset b.size k n && within a.reg a.offset a.size k' n')
  | _ => false

/-- Whether two ranges in the memory of `f` are known to share no byte. -/
def separate (f : Function) (k n k' n' : Nat) : Bool :=
  bif (k / 4294967296).beq (k' / 4294967296) then
    n.ble (keyFrom k k') && (keyFrom k k' + n').ble 4294967296
  else inFrame f.stack k n || inFrame f.stack k' n' || f.assume.any (saysApart k n k' n')

/-- Whether the address is known to be a multiple of `n`. -/
def wholeKey (f : Function) (k n : Nat) : Bool :=
  (k % n).beq 0 && (n.beq 1 || (k / 4294967296).beq 2 || (k / 4294967296).beq 0 || f.assume.any fun
    | .multipleOf reg m => reg.toNat.beq (k / 4294967296) && (m % n).beq 0
    | _ => false)

/-- Whether the code of `f` may load these `n` bytes, or store them. -/
def mayUse (f : Function) (k n : Nat) (store : Bool) : Bool :=
  (inFrame f.stack k n && (k % n).beq 0) ||
    ((k % 4294967296 + n).ble 4294967296 && f.memory.any (fun p => inPart p k n && (!store || p.use.writes)) &&
      wholeKey f k n)

/-- The bytes are in the frame of `f` or in memory that it gets from its caller. -/
def Here (f : Function) (k n : Nat) : Prop := inFrame f.stack k n = true ∨ ∃ p ∈ f.memory, inPart p k n = true

/-! ## Where the bytes are -/

variable {f : Function} {S : Stack} {r : Regs}

theorem keyAddress_plus (r : Regs) (k j : Nat) : keyAddress r (keyPlus k j) = keyAddress r k + .ofNat 32 j := by
  have quotient : keyPlus k j / 4294967296 = k / 4294967296 := by unfold keyPlus; omega
  have rest : BitVec.ofNat 32 (keyPlus k j) = .ofNat 32 k + .ofNat 32 j := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold keyPlus; omega
  rw [keyAddress, keyAddress, quotient, rest, BitVec.add_assoc]

theorem keyAddress_from (r : Regs) {k k' : Nat} (same : k / 4294967296 = k' / 4294967296) :
    keyAddress r k' = keyAddress r k + .ofNat 32 (keyFrom k k') := by
  have rest : BitVec.ofNat 32 k' = .ofNat 32 k + .ofNat 32 (keyFrom k k') := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold keyFrom; omega
  rw [keyAddress, keyAddress, same, rest, BitVec.add_assoc]

theorem keyAddress_add (r : Regs) (k j : Nat) (fits : k % 4294967296 + j < 4294967296) :
    keyAddress r (k + j) = keyAddress r k + .ofNat 32 j := by
  have : (k + j) / 4294967296 = k / 4294967296 := by omega
  rw [keyAddress, keyAddress, this, BitVec.ofNat_add, BitVec.add_assoc]

/-- An address in the stack frame, counted from the first stack pointer. -/
theorem frame_address {stack k n : Nat} (frame : inFrame stack k n = true)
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

theorem inFrame_byte {stack k n j : Nat} (frame : inFrame stack k n = true) (hj : j < n) :
    inFrame stack (k + j) 1 = true := by
  simp only [inFrame, Bool.and_eq_true, Nat.ble_eq] at *
  obtain ⟨⟨reg, low⟩, high⟩ := frame
  have reg := Nat.eq_of_beq_eq_true reg
  exact ⟨⟨by rw [show (k + j) / 4294967296 = 2 by omega]; rfl, by omega⟩, by omega⟩

theorem within_iff {reg : Reg} {offset : Word} {size k n : Nat} : within reg offset size k n = true ↔
    k / 4294967296 = reg.toNat ∧ keyFrom offset.toNat k + n ≤ size := by
  simp only [within, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨fun h => ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩, fun h => ⟨by rw [h.1]; exact Nat.beq_refl _, h.2⟩⟩

theorem within_address {reg : Reg} {offset : Word} {size k n : Nat} (inside : within reg offset size k n = true) :
    keyAddress r k = read r reg + offset + .ofNat 32 (keyFrom offset.toNat k) := by
  obtain ⟨same, _⟩ := within_iff.1 inside
  have rest : BitVec.ofNat 32 k = offset + .ofNat 32 (keyFrom offset.toNat k) := by
    refine BitVec.eq_of_toNat_eq ?_
    have := offset.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold keyFrom; omega
  rw [keyAddress, same, BitVec.ofNat_toNat, BitVec.setWidth_eq, rest, BitVec.add_assoc]

/-- A region has the bytes that these keys name. -/
theorem within_has {reg : Reg} {offset : Word} {size k n j : Nat} {w : Bool}
    (inside : within reg offset size k n = true) (hj : j < n) :
    Region.Has ⟨read r reg + offset, size, w⟩ (keyAddress r k + .ofNat 32 j) 1 := by
  have fits := (within_iff.1 inside).2
  rw [within_address inside]
  generalize read r reg + offset = base
  show (base + _ + _ - base).toNat + 1 ≤ size
  rw [show base + BitVec.ofNat 32 (keyFrom offset.toNat k) + BitVec.ofNat 32 j - base =
    .ofNat 32 (keyFrom offset.toNat k + j) by rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat]
  have := Nat.mod_le (keyFrom offset.toNat k + j) (2 ^ 32)
  omega

theorem inPart_has {p : Memory} {k n j : Nat} (inside : inPart p k n = true) (hj : j < n) :
    (p.region r).Has (keyAddress r k + .ofNat 32 j) 1 := within_has inside hj

/-- A part begins at this key. -/
theorem inPart_keyOf (p : Memory) : inPart p (keyOf p.reg.toNat p.offset) p.size = true := by
  have := p.offset.isLt
  refine within_iff.2 ?_
  unfold keyOf keyFrom
  omega

/-- A byte that a region has is so many bytes behind its first one. -/
theorem has_byte {g : Region} {a : Word} (has : g.Has a 1) : ∃ n < g.size, a = g.base + .ofNat 32 n := by
  refine ⟨(a - g.base).toNat, has, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem region_has {g : Region} {n : Nat} (hn : n < g.size) : g.Has (g.base + .ofNat 32 n) 1 := by
  show (g.base + _ - g.base).toNat + 1 ≤ g.size
  rw [show g.base + BitVec.ofNat 32 n - g.base = .ofNat 32 n by bv_omega, BitVec.toNat_ofNat]
  have := Nat.mod_le n (2 ^ 32)
  omega

theorem _root_.Matchmark.Calls.Use.writes_iff {use : Use} : use.writes = true ↔ use ≠ .read := by
  cases use <;> simp [Use.writes]

/-- The bytes in the frame are in the stack and below the stack pointer. -/
theorem frame_free {k n j : Nat} (ready : f.Ready S r) (frame : inFrame f.stack k n = true) (hj : j < n) :
    S.Has (keyAddress r k + .ofNat 32 j) ∧ S.Free r (keyAddress r k + .ofNat 32 j) := by
  have room := ready.room
  have inside := ready.inside
  obtain ⟨_, low, high, address⟩ := frame_address frame (Nat.le_of_add_left_le room)
  have address := address (by omega)
  have := (read r 2#5).isLt
  have total : (keyAddress r k + .ofNat 32 j).toNat = (keyAddress r k).toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [Stack.Has, Stack.Free, total]
  omega

/-- The bytes that the caller gives are not below the stack pointer. -/
theorem part_free {p : Memory} {k n j : Nat} (ready : f.Ready S r) (hp : p ∈ f.memory) (inside : inPart p k n = true)
    (hj : j < n) : ¬ S.Free r (keyAddress r k + .ofNat 32 j) :=
  ready.memory p hp _ (inPart_has inside hj)

/-- Two such ranges share no byte. -/
theorem separate_holds {k n k' n' : Nat} (ready : f.Ready S r) (here : Here f k n) (here' : Here f k' n')
    (h : separate f k n k' n' = true) {j j' : Nat} (hj : j < n) (hj' : j' < n') :
    keyAddress r k + .ofNat 32 j ≠ keyAddress r k' + .ofNat 32 j' := by
  unfold separate at h
  cases reg : (k / 4294967296).beq (k' / 4294967296) <;> rw [reg] at h
  · have ne : k / 4294967296 ≠ k' / 4294967296 := fun same => by rw [same, Nat.beq_refl] at reg; cases reg
    simp only [Bool.cond_false, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with (h | h) | ⟨cond, mem, h⟩
    · intro same
      rcases here' with h' | ⟨p, hp, h'⟩
      · simp only [inFrame, Bool.and_eq_true] at h h'
        exact ne ((Nat.eq_of_beq_eq_true h.1.1).trans (Nat.eq_of_beq_eq_true h'.1.1).symm)
      · exact part_free ready hp h' hj' (same ▸ (frame_free ready h hj).2)
    · intro same
      rcases here with h' | ⟨p, hp, h'⟩
      · simp only [inFrame, Bool.and_eq_true] at h h'
        exact ne ((Nat.eq_of_beq_eq_true h'.1.1).trans (Nat.eq_of_beq_eq_true h.1.1).symm)
      · exact part_free ready hp h' hj (same ▸ (frame_free ready h hj').2)
    · cases cond with
      | apart a b =>
        have holds := ready.assume _ mem
        simp only [saysApart, Bool.or_eq_true, Bool.and_eq_true] at h
        intro same
        rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact holds _ ⟨within_has ha hj, same ▸ within_has hb hj'⟩
        · exact holds _ ⟨same ▸ within_has ha hj', within_has hb hj⟩
      | eq | below | multipleOf | signed => cases h
  · have same := Nat.eq_of_beq_eq_true reg
    simp only [Bool.cond_true, Bool.and_eq_true, Nat.ble_eq] at h
    rw [keyAddress_from r same]
    generalize keyAddress r k = a
    intro eq
    have : BitVec.ofNat 32 j = .ofNat 32 (keyFrom k k') + .ofNat 32 j' := by bv_omega
    have := congrArg BitVec.toNat this
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega

theorem separate_ne {k n k' n' : Nat} (h : separate f k n k' n' = true) (some : 0 < n) : k ≠ k' := by
  rintro rfl
  unfold separate at h
  rw [Nat.beq_refl] at h
  simp only [Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, keyFrom] at h
  omega

/-- The code may use these bytes. -/
theorem mayUse_holds {k n : Nat} {store : Bool} (ready : f.Ready S r) (may : mayUse f k n store = true)
    (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    allowed (f.regions r) (keyAddress r k) n store = true ∧ Here f k n ∧ k % 4294967296 + n ≤ 4294967296 := by
  have aligned := ready.aligned
  have below := (read r 2#5).isLt
  simp only [mayUse, Bool.or_eq_true] at may
  rcases may with may | may
  · obtain ⟨frame, whole⟩ := Bool.and_eq_true_iff.1 may
    have whole := Nat.eq_of_beq_eq_true whole
    have room : f.stack ≤ (read r 2#5).toNat := Nat.le_of_add_left_le ready.room
    obtain ⟨reg, low, high, address⟩ := frame_address frame room
    have address := address (by omega)
    refine ⟨?_, .inl frame, high⟩
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rcases hn with rfl | rfl | rfl <;> omega, List.any_eq_true.2 ⟨_, .head _, ?_⟩⟩
    simp only [Bool.or_true, Bool.and_true, decide_eq_true_eq, Region.Has]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true] at may
    obtain ⟨⟨high, p, hp, inside, uses⟩, whole⟩ := may
    refine ⟨?_, .inr ⟨p, hp, inside⟩, high⟩
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, List.any_eq_true.2 ⟨p.region r, .tail _ (List.mem_map.2 ⟨p, hp, rfl⟩), ?_⟩⟩
    · simp only [wholeKey, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at whole
      obtain ⟨low, whole⟩ := whole
      have low := Nat.eq_of_beq_eq_true low
      suffices h : (read r (.ofNat 5 (k / 4294967296))).toNat % n = 0 by
        rw [keyAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
        rcases hn with rfl | rfl | rfl <;> omega
      rcases whole with ((one | sp) | zero) | ⟨cond, mem, whole⟩
      · rw [Nat.eq_of_beq_eq_true one]; exact Nat.mod_one _
      · rw [Nat.eq_of_beq_eq_true sp]
        show (read r 2#5).toNat % n = 0
        rcases hn with rfl | rfl | rfl <;> omega
      · rw [Nat.eq_of_beq_eq_true zero]
        exact Nat.zero_mod n
      · cases cond with
        | multipleOf reg m =>
          have holds : (read r reg).toNat % m = 0 := ready.assume _ mem
          obtain ⟨same, part⟩ := Bool.and_eq_true_iff.1 whole
          rw [← Nat.eq_of_beq_eq_true same, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact Nat.mod_eq_zero_of_dvd
            (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true part)) (Nat.dvd_of_mod_eq_zero holds))
        | eq | below | apart | signed => cases whole
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · have fits := (within_iff.1 inside).2
        show (keyAddress r k - (read r p.reg + p.offset)).toNat + n ≤ p.size
        rw [within_address (r := r) inside]
        generalize read r p.reg + p.offset = base
        rw [show base + BitVec.ofNat 32 (keyFrom p.offset.toNat k) - base = .ofNat 32 (keyFrom p.offset.toNat k) by
          bv_omega, BitVec.toNat_ofNat]
        have := Nat.mod_le (keyFrom p.offset.toNat k) (2 ^ 32)
        omega
      · cases store with
        | false => rfl
        | true =>
          have : p.use ≠ .read := Use.writes_iff.1 (by simpa using uses)
          simpa [Memory.region] using this

theorem Here.plus {k n j : Nat} (here : Here f k n) (hj : j < n) : Here f (keyPlus k j) 1 := by
  rcases here with frame | ⟨p, hp, inside⟩
  · refine .inl ?_
    simp only [inFrame, Bool.and_eq_true, Nat.ble_eq] at *
    obtain ⟨⟨reg, low⟩, high⟩ := frame
    have reg := Nat.eq_of_beq_eq_true reg
    have : keyPlus k j = k + j := by unfold keyPlus; omega
    rw [this]
    exact ⟨⟨by rw [show (k + j) / 4294967296 = 2 by omega]; rfl, by omega⟩, by omega⟩
  · refine .inr ⟨p, hp, within_iff.2 ?_⟩
    obtain ⟨same, small⟩ := within_iff.1 inside
    unfold keyFrom at small ⊢
    unfold keyPlus
    omega

/-- A byte of a range is also there. -/
theorem Here.byte {k n j : Nat} (here : Here f k n) (hj : j < n) (fits : k % 4294967296 + n ≤ 4294967296) :
    Here f (k + j) 1 := by
  have := here.plus hj
  rwa [show keyPlus k j = k + j by unfold keyPlus; omega] at this

end Matchmark.Prove.Sat
