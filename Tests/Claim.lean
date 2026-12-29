/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Challenge
import Matchmark.Prove.Memory

open Matchmark Matchmark.RV32

private def regs : Regs := fun i => if i = 2#5 then 100#32 else 0#32
private def part : Part := ⟨2#5, 4#32, 8, .write⟩

example : part.region regs = ⟨104#32, 8, true⟩ := by rfl
example : part.region (write regs 2#5 200#32) = ⟨204#32, 8, true⟩ := by rfl
example : (part.region regs).Has 111#32 1 := by decide
example : ¬ (part.region regs).Has 112#32 1 := by decide
example : (Part.region ⟨0#5, 0xfffffffe#32, 4, .scratch⟩ regs).Has 1#32 1 := by decide
example : ¬ (Part.region ⟨0#5, 0#32, 0, .write⟩ regs).Has 0#32 1 := by decide

private def claim (parts : List Part) : Claim := ⟨[], [], [], [], parts, []⟩
private def w : Part := ⟨0#5, 4#32, 4, .write⟩
private def r : Part := ⟨0#5, 4#32, 4, .read⟩
private def s : Part := ⟨0#5, 4#32, 4, .scratch⟩

example : (claim [s]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim [w, s]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, w, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim [r, s]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, r, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim [s]).mayDifferAt regs 8#32 := by
  simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim []).mayDifferAt regs 4#32 := by simp [Claim.mayDifferAt, claim]
example : (Part.region ⟨2#5, 0#32, 4, .write⟩ regs).base =
    (Part.region ⟨0#5, 100#32, 4, .scratch⟩ regs).base := by decide


private def store : Word := 0x40b02023#32
private def ret : Word := 0x00008067#32

private theorem stuck {code : List Encoded} {parts : List Region} {index : Nat}
    (h : ∀ state, step code parts index state = none) (e : Exit) (state : State) :
    ¬ Returns code parts e index state := by
  intro returns
  cases returns with
  | ret h' => rw [h] at h'; cases h'
  | step h' _ => rw [h] at h'; cases h'

private theorem leftStuck {c : Claim} (h : ∀ e state, ¬ Returns c.left (c.parts state.regs) e 0 state) :
    ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, same⟩ => have ⟨_, _, ha, _⟩ := same r hr; h _ _ ha,
    fun ⟨_, _, _, _, ha, _⟩ => h _ _ ha⟩

private def storeClaim (p : Part) : Claim :=
  ⟨[store, ret], [ret], [], [], [p], []⟩

set_option maxRecDepth 4096 in
private theorem noStore (p : Part)
    (h : p = ⟨0#5, 1024#32, 4, .read⟩ ∨ p = ⟨0#5, 1020#32, 4, .write⟩ ∨
      p = ⟨0#5, 1024#32, 0, .write⟩) :
    ¬ (storeClaim p).Equivalent ∧ ¬ (storeClaim p).Different := by
  rcases h with rfl | rfl | rfl <;>
    apply leftStuck <;> intro e state <;>
    apply stuck (fun _ => ?_) <;>
    simp [storeClaim, store, ret, Claim.parts, Part.region,
      step, Encoded.decode, decode, allowed, Region.Has, RV32.read, Store.size]

example : ¬ (storeClaim ⟨0#5, 1024#32, 4, .read⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1024#32, 4, .read⟩).Different := noStore _ (Or.inl rfl)
example : ¬ (storeClaim ⟨0#5, 1020#32, 4, .write⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1020#32, 4, .write⟩).Different := noStore _ (Or.inr (Or.inl rfl))
example : ¬ (storeClaim ⟨0#5, 1024#32, 0, .write⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1024#32, 0, .write⟩).Different := noStore _ (Or.inr (Or.inr rfl))

private def zeroExit : Exit := ⟨0#32, regs, fun _ => 0#8⟩
private def changedExit : Exit := ⟨0#32, regs, fun a => if a = 4#32 then 1#8 else 0#8⟩
example : ¬ (claim []).Agree regs zeroExit changedExit := by
  intro h
  have bad := h.2.2 4#32 (by simp [Claim.mayDifferAt, claim])
  simp [zeroExit, changedExit] at bad
example : ¬ (claim [w, s]).Agree regs zeroExit changedExit := by
  intro h
  have bad := h.2.2 4#32 (by simp [Claim.mayDifferAt, claim, w, s, Part.region, Region.Has, RV32.read])
  simp [zeroExit, changedExit] at bad
example : (claim [s]).Agree regs zeroExit changedExit := by
  refine ⟨rfl, (fun _ _ => rfl), ?_⟩
  intro address outside
  have h : address ≠ 4#32 := by
    intro eq
    subst address
    exact outside (by simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read])
  simp [zeroExit, changedExit, h]

#guard (Challenge.header (claim [w, s])).contains "  memory := [⟨0#5, 0x00000004#32, 4, .write⟩, ⟨0#5, 0x00000004#32, 4, .scratch⟩]"

-- A part that has a byte counts for it, even if it does not have the bytes behind it.
example : ¬ (claim [s, ⟨0#5, 4#32, 1, .write⟩]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read]

-- A part at `x0` has a fixed address, whatever the registers function holds there.
example : (Part.region ⟨0#5, 4#32, 4, .write⟩ (fun _ => 100#32)).base = 4#32 := by rfl

-- The statement names every part, with its own register.
#guard (Challenge.header (claim [⟨2#5, 8#32, 4, .read⟩, ⟨31#5, 0#32, 2, .write⟩, s])).contains
  "  memory := [⟨2#5, 0x00000008#32, 4, .read⟩, ⟨31#5, 0x00000000#32, 2, .write⟩, ⟨0#5, 0x00000004#32, 4, .scratch⟩]"

/-- Both runs use the parts fixed by the registers on entry. -/
example (c : Claim) (h : c.Equivalent) (initial : State) (allowed : c.Allows initial) :
    ∃ a b, Returns c.left (c.parts initial.regs) a 0 initial ∧
      Returns c.right (c.parts initial.regs) b 0 initial ∧ c.Agree initial.regs a b :=
  h.sameResult initial allowed

/-- Changing a base register does not move a part after entry. -/
private def movingCode : List Encoded := [0x00000113#32, 0x40b02023#32, 0x00008067#32]
private def initial : State := ⟨fun i => if i = 2#5 then 1024#32 else 0#32, fun _ => 0#8⟩
private def movingClaim : Claim := ⟨movingCode, movingCode, [], [], [⟨2#5, 0#32, 4, .write⟩], []⟩
private def changed : State := ⟨write initial.regs 2#5 0#32, initial.mem⟩
example : step movingCode (movingClaim.parts initial.regs) 0 initial = some (.at 1 changed) := by rfl
example : step movingCode (movingClaim.parts initial.regs) 1 changed ≠ none := by
  simp [step, movingCode, movingClaim, Claim.parts, Part.region, initial, changed, RV32.read, write,
    Encoded.decode, decode, allowed, Region.Has, Store.size]
example : movingClaim.parts initial.regs = [⟨1024#32, 4, true⟩] := by rfl
example : read changed.regs 2#5 = 0#32 := by rfl

-- Parts can touch, overlap at one byte, wrap around, or contain each other.
private def partAt (base size : Nat) : Part := ⟨0#5, .ofNat 32 base, size, .write⟩
private def apartAt (a b : Part) : Prop := (Cond.apart a b).Holds regs

example : apartAt (partAt 4 4) (partAt 8 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : apartAt (partAt 8 4) (partAt 4 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 4 4) (partAt 7 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 7 4) (partAt 4 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 4294967294 4) (partAt 1 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 1 4) (partAt 4294967294 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 4 8) (partAt 6 1) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 6 1) (partAt 4 8) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide

#guard Challenge.cond (.multipleOf 10#5 4) == ".multipleOf 10#5 4"
#guard Challenge.cond (.apart (partAt 4 4) (partAt 8 4)) ==
  ".apart ⟨0#5, 0x00000004#32, 4, .write⟩ ⟨0#5, 0x00000008#32, 4, .write⟩"

example : (Cond.multipleOf 2#5 4).Holds regs := by
  simp [Cond.Holds, RV32.read, regs]
example : ¬ (Cond.multipleOf 2#5 8).Holds regs := by
  simp [Cond.Holds, RV32.read, regs]
-- `x0` is zero, whatever a state says about it.
example : (Cond.multipleOf 0#5 4).Holds (fun _ => 1#32) := by
  simp [Cond.Holds, RV32.read]

#guard (Challenge.header ⟨[], [], [.multipleOf 10#5 4], [], [], []⟩).contains ".multipleOf 10#5 4"

-- A signed range: both ends count, and the number next to each end does not.
private def inBits (bits : Nat) (value : Word) : Prop := (Cond.signed 1#5 bits).Holds (fun _ => value)

example : inBits 8 0x7f ∧ inBits 8 0xffffff80 ∧ inBits 8 0 ∧ inBits 8 0xffffffff := by
  simp [inBits, Cond.Holds, RV32.read]
example : ¬ inBits 8 0x80 := by simp [inBits, Cond.Holds, RV32.read]
example : ¬ inBits 8 0xffffff7f := by simp [inBits, Cond.Holds, RV32.read]
example : inBits 16 0x7fff ∧ inBits 16 0xffff8000 ∧ inBits 16 0x80 := by
  simp [inBits, Cond.Holds, RV32.read]
example : ¬ inBits 16 0x8000 := by simp [inBits, Cond.Holds, RV32.read]
example : ¬ inBits 16 0xffff7fff := by simp [inBits, Cond.Holds, RV32.read]
-- `x0` is zero, whatever a state says about it.
example : (Cond.signed 0#5 8).Holds (fun _ => 0x80#32) := by
  simp [Cond.Holds, RV32.read]

#guard Challenge.cond (.signed 10#5 8) == ".signed 10#5 8"
#guard Challenge.cond (.signed 11#5 16) == ".signed 11#5 16"
#guard (Challenge.header ⟨[], [], [.signed 10#5 8], [], [], []⟩).contains ".signed 10#5 8"

-- Swapping two stores is observable when their addresses can coincide.
private def storeA : Word := 0x00c52023#32
private def storeB : Word := 0x00d5a023#32
private def pa : Part := ⟨10#5, 0#32, 4, .write⟩
private def pb : Part := ⟨11#5, 0#32, 4, .write⟩
private def ordered (conditions : List Cond) : Claim :=
  ⟨[storeA, storeB, ret], [storeB, storeA, ret], conditions, [], [pa, pb], []⟩

example : (ordered [.multipleOf 10#5 4, .multipleOf 11#5 4]).Different := by
  let r : Regs := fun i => if i = 12#5 then 1#32 else if i = 13#5 then 2#32 else 0#32
  let m : Mem := fun _ => 0#8
  let mA := writeMem m 0#32 1#32 4
  let mB := writeMem m 0#32 2#32 4
  let mAB := writeMem mA 0#32 2#32 4
  let mBA := writeMem mB 0#32 1#32 4
  refine ⟨⟨r, m⟩, ⟨0#32, r, mAB⟩, ⟨0#32, r, mBA⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Claim.Allows, ordered, Cond.Holds, RV32.read, r]
  · apply Returns.step (index' := 1) (s' := ⟨r, mA⟩)
    · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
        allowed, Region.Has, Encoded.decode, decode, RV32.read, Store.size, r, mA]
    · apply Returns.step (index' := 2) (s' := ⟨r, mAB⟩)
      · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
          allowed, Region.Has, Encoded.decode, decode, RV32.read, Store.size, r, mAB]
      · simp [Returns.ret, step, ordered, storeA, storeB, ret, Encoded.decode, decode, RV32.read, r]
  · apply Returns.step (index' := 1) (s' := ⟨r, mB⟩)
    · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
        allowed, Region.Has, Encoded.decode, decode, RV32.read, Store.size, r, mB]
    · apply Returns.step (index' := 2) (s' := ⟨r, mBA⟩)
      · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
          allowed, Region.Has, Encoded.decode, decode, RV32.read, Store.size, r, mBA]
      · simp [Returns.ret, step, ordered, storeA, storeB, ret, Encoded.decode, decode, RV32.read, r]
  · simp [Exit.Aligned]
  · simp [Exit.Aligned]
  · intro agree
    have bad := agree.2.2 0#32 (by simp [Claim.mayDifferAt, ordered, pa, pb, Part.region, RV32.read, r])
    simp [mAB, mBA, mA, mB, m, writeMem] at bad

-- Without an alignment condition, an allowed input can make the first store get stuck.
private def misalignedRegs : Regs := fun i =>
  if i = 10#5 then 1#32 else if i = 11#5 then 8#32 else 0#32
private def misaligned : State := ⟨misalignedRegs, fun _ => 0#8⟩

example : ¬ (ordered [.multipleOf 11#5 4, .apart pa pb]).Equivalent := by
  intro equivalent
  have permitted : (ordered [.multipleOf 11#5 4, .apart pa pb]).Allows misaligned := by
    refine ⟨?_, by simp [ordered]⟩
    simp only [ordered, List.mem_cons, List.not_mem_nil, or_false]
    intro cond member
    rcases member with rfl | rfl
    · simp [Cond.Holds, RV32.read, misaligned, misalignedRegs]
    · rw [Cond.Holds, Matchmark.Prove.apart_iff]
      decide
  obtain ⟨a, _, ha, _⟩ := equivalent.sameResult misaligned permitted
  have impossible : step (ordered [.multipleOf 11#5 4, .apart pa pb]).left
      ((ordered [.multipleOf 11#5 4, .apart pa pb]).parts misaligned.regs) 0 misaligned = none := by
    simp [step, ordered, storeA, storeB, ret, Encoded.decode, decode, RV32.read, misaligned, misalignedRegs,
      allowed, Store.size]
  cases ha with
  | ret h => rw [impossible] at h; cases h
  | step h _ => rw [impossible] at h; cases h

private theorem distinctBytes (r : Regs) (h : (Cond.apart pa pb).Holds r)
    (i j : Nat) (hi : i < 4) (hj : j < 4) :
    read r 10#5 + BitVec.ofNat 32 i ≠ read r 11#5 + BitVec.ofNat 32 j := by
  intro equal
  apply h (read r 10#5 + BitVec.ofNat 32 i)
  constructor
  · have sub : read r 10#5 + BitVec.ofNat 32 i - read r 10#5 = BitVec.ofNat 32 i := by bv_omega
    simp only [Part.region, pa, Region.Has, BitVec.add_zero, sub, BitVec.toNat_ofNat]
    omega
  · rw [equal]
    have sub : read r 11#5 + BitVec.ofNat 32 j - read r 11#5 = BitVec.ofNat 32 j := by bv_omega
    simp only [Part.region, pb, Region.Has, BitVec.add_zero, sub, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 3000000 in
private theorem storesCommute (r : Regs) (m : Mem) (h : (Cond.apart pa pb).Holds r) :
    writeMem (writeMem m (read r 10#5) (read r 12#5) 4) (read r 11#5) (read r 13#5) 4 =
    writeMem (writeMem m (read r 11#5) (read r 13#5) 4) (read r 10#5) (read r 12#5) 4 := by
  have sep : ∀ i < 4, ∀ j < 4,
      read r 10#5 + BitVec.ofNat 32 i ≠ read r 11#5 + BitVec.ofNat 32 j :=
    fun i hi j hj => distinctBytes r h i j hi hj
  have h00 := sep 0 (by decide) 0 (by decide)
  have h01 := sep 0 (by decide) 1 (by decide)
  have h02 := sep 0 (by decide) 2 (by decide)
  have h03 := sep 0 (by decide) 3 (by decide)
  have h10 := sep 1 (by decide) 0 (by decide)
  have h11 := sep 1 (by decide) 1 (by decide)
  have h12 := sep 1 (by decide) 2 (by decide)
  have h13 := sep 1 (by decide) 3 (by decide)
  have h20 := sep 2 (by decide) 0 (by decide)
  have h21 := sep 2 (by decide) 1 (by decide)
  have h22 := sep 2 (by decide) 2 (by decide)
  have h23 := sep 2 (by decide) 3 (by decide)
  have h30 := sep 3 (by decide) 0 (by decide)
  have h31 := sep 3 (by decide) 1 (by decide)
  have h32 := sep 3 (by decide) 2 (by decide)
  have h33 := sep 3 (by decide) 3 (by decide)
  simp only [BitVec.add_zero] at *
  funext address
  simp only [writeMem, BitVec.add_assoc]
  by_cases a0 : address = read r 10#5 <;> by_cases a1 : address = read r 10#5 + 1#32 <;>
    by_cases a2 : address = read r 10#5 + 2#32 <;> by_cases a3 : address = read r 10#5 + 3#32 <;>
    by_cases b0 : address = read r 11#5 <;> by_cases b1 : address = read r 11#5 + 1#32 <;>
    by_cases b2 : address = read r 11#5 + 2#32 <;> by_cases b3 : address = read r 11#5 + 3#32 <;>
    simp_all <;> bv_omega

example : (ordered [.multipleOf 10#5 4, .multipleOf 11#5 4, .apart pa pb]).Equivalent := by
  constructor
  · let r : Regs := fun i => if i = 11#5 then 4#32 else 0#32
    refine ⟨⟨r, fun _ => 0#8⟩, ?_, by simp [ordered]⟩
    simp only [ordered, List.mem_cons, List.not_mem_nil, or_false]
    intro c member
    rcases member with rfl | rfl | rfl
    · decide
    · decide
    · rw [Cond.Holds, Matchmark.Prove.apart_iff]
      decide
  · intro ⟨r, m⟩ allows
    have ha : (read r 10#5).toNat % 4 = 0 := by
      simpa [Cond.Holds] using allows.1 (.multipleOf 10#5 4) (by simp [ordered])
    have hb : (read r 11#5).toNat % 4 = 0 := by
      simpa [Cond.Holds] using allows.1 (.multipleOf 11#5 4) (by simp [ordered])
    have apart : (Cond.apart pa pb).Holds r := allows.1 _ (by simp [ordered])
    have selfA : (4294967296 - (read r 10#5).toNat + (read r 10#5).toNat) % 4294967296 = 0 := by
      have bound := (read r 10#5).isLt
      omega
    have selfB : (4294967296 - (read r 11#5).toNat + (read r 11#5).toNat) % 4294967296 = 0 := by
      have bound := (read r 11#5).isLt
      omega
    let a := read r 10#5
    let b := read r 11#5
    let va := read r 12#5
    let vb := read r 13#5
    let ma := writeMem m a va 4
    let mb := writeMem m b vb 4
    let mab := writeMem ma b vb 4
    let mba := writeMem mb a va 4
    have same : mab = mba := storesCommute r m apart
    refine ⟨⟨read r 1#5 &&& 0xfffffffe#32, r, mab⟩,
      ⟨read r 1#5 &&& 0xfffffffe#32, r, mba⟩, ?_, ?_, ?_⟩
    · apply Returns.step (index' := 1) (s' := ⟨r, ma⟩)
      · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
          allowed, Region.Has, Encoded.decode, decode, Store.size, a, va, ma, ha, selfA]
      · apply Returns.step (index' := 2) (s' := ⟨r, mab⟩)
        · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
            allowed, Region.Has, Encoded.decode, decode, Store.size, b, vb, mab, hb, selfB]
        · exact .ret rfl
    · apply Returns.step (index' := 1) (s' := ⟨r, mb⟩)
      · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
          allowed, Region.Has, Encoded.decode, decode, Store.size, b, vb, mb, hb, selfB]
      · apply Returns.step (index' := 2) (s' := ⟨r, mba⟩)
        · simp [step, ordered, storeA, storeB, ret, Claim.parts, Part.region, pa, pb,
            allowed, Region.Has, Encoded.decode, decode, Store.size, a, va, mba, ha, selfA]
        · exact .ret rfl
    · refine ⟨rfl, (fun _ _ => rfl), ?_⟩
      intro address _
      exact congrFun same address

-- A claim without given numbers has no `known` line in its statement.
#guard Challenge.header (claim [w]) ==
  "import Matchmark.Trusted.Claim\n\nopen Matchmark Matchmark.RV32\n\ndef claim : Claim where\n  left := []\n" ++
    "  right := []\n  assume := []\n  mayDiffer := []\n  memory := [⟨0#5, 0x00000004#32, 4, .write⟩]\n\n"

-- Given numbers come behind the parts, one byte each, from the first address on.
#guard (Challenge.header { claim [r] with known := [⟨2#5, 4#32, [0x01#8, 0xff#8, 0#8, 0#8]⟩] }).endsWith
  "  memory := [⟨0#5, 0x00000004#32, 4, .read⟩]\n  known := [⟨2#5, 0x00000004#32, [0x01#8, 0xff#8, 0x00#8, 0x00#8]⟩]\n\n"

-- Every part with given numbers is in the statement.
#guard (Challenge.header { claim [r] with known := [⟨2#5, 4#32, [1#8]⟩, ⟨0#5, 8#32, [2#8]⟩] }).endsWith
  "  known := [⟨2#5, 0x00000004#32, [0x01#8]⟩, ⟨0#5, 0x00000008#32, [0x02#8]⟩]\n\n"

-- Byte `i` of given numbers is at the register's value plus the offset plus `i`.
private def given : Known := ⟨2#5, 4#32, [1#8, 2#8]⟩
private def givenMem : Mem := fun a => if a = 104#32 then 1#8 else if a = 105#32 then 2#8 else 0#8
private theorem givenHolds : given.Holds ⟨regs, givenMem⟩ := by
  simp [Known.Holds, given, givenMem, RV32.read, regs]
private theorem givenFails : ¬ given.Holds ⟨regs, fun _ => 0#8⟩ := by
  simp [Known.Holds, given]
example : ¬ given.Holds ⟨regs, fun a => if a = 104#32 then 2#8 else if a = 105#32 then 1#8 else 0#8⟩ := by
  simp [Known.Holds, given, RV32.read, regs]
example : ¬ given.Holds ⟨fun _ => 0#32, givenMem⟩ := by
  simp [Known.Holds, given, givenMem, RV32.read]

-- Given numbers at x0 are at the offset, whatever the register file holds for x0.
example : (⟨0#5, 104#32, [1#8]⟩ : Known).Holds ⟨fun _ => 4#32, givenMem⟩ := by
  simp [Known.Holds, givenMem, RV32.read]

-- An input counts only if its memory holds the given numbers.
private def withGiven : Claim := { claim [r] with known := [given] }
example : withGiven.Allows ⟨regs, givenMem⟩ :=
  ⟨by simp [withGiven, claim], by simpa [withGiven] using givenHolds⟩
example : ¬ withGiven.Allows ⟨regs, fun _ => 0#8⟩ :=
  fun ⟨_, h⟩ => givenFails (h given (by simp [withGiven]))

-- Two given numbers for one byte leave no input that counts, so neither verdict holds.
private def clash : Claim := { claim [] with known := [⟨0#5, 0#32, [1#8]⟩, ⟨0#5, 0#32, [2#8]⟩] }
private theorem noneCounts (s : State) : ¬ clash.Allows s := by
  intro ⟨_, h⟩
  have a := h ⟨0#5, 0#32, [1#8]⟩ (by simp [clash]) (1#8, 0) (by simp)
  have b := h ⟨0#5, 0#32, [2#8]⟩ (by simp [clash]) (2#8, 0) (by simp)
  simp at a b
  rw [a] at b
  exact absurd b (by decide)
example : ¬ clash.Equivalent := fun ⟨⟨s, h⟩, _⟩ => noneCounts s h
example : ¬ clash.Different := fun ⟨s, _, _, h, _⟩ => noneCounts s h
