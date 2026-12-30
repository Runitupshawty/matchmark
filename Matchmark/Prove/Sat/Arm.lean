/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Compare
import Matchmark.Trusted.ArmClaim

/-!
# Arm instructions as calculations that already have clauses

`Step` turns the calculations of RISC-V into rows and clauses. An Arm instruction does nothing but a few of
the same calculations: one for its result, and some for the flags. So it is written down as such a list
here, and needs no clauses of its own.

The calculations work on 32 registers, of which the first is always zero. The Arm registers `r0` to `r14` are
in 2 to 16, each flag is one bit of a register from 17 to 20, and those from 21 on hold numbers on the way.
Register 1 is free: in RISC-V code it holds the address to return to.

`calculations_run` says that this is right: the calculations end with what the Arm code returns with.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat.Arm

open Armv6M

/-- Where an Arm register is. -/
def place (i : Reg) : RV32.Reg := .ofNat 5 (i.val + 2)

/-- The register that has this flag in one of its bits. -/
def flagPlace : Flag → RV32.Reg
  | .n => 17#5 | .z => 18#5 | .c => 19#5 | .v => 20#5

/-- The bit that is the flag. For most flags it is the highest one, where the sign of a number is. -/
def flagBit : Flag → Nat
  | .z => 0
  | _ => 31

/-- The number with only this flag's bit, or zero. -/
def flagWord (f : Flag) (value : Bool) : Word := if value then 1#32 <<< flagBit f else 0#32

/-- The flags N and Z for the number in register `i`. -/
def signAndZero (i : RV32.Reg) : List RV32.Instr :=
  [.reg .or 17#5 i 0#5, .imm .sltu 18#5 i 1#32]

/--
The flags C and V, in their highest bits, for `a + b + carry`. The sum is in register 21, and it does not
matter what the carry into the lowest bit was. `a - b` is `a + ~b + 1`. These calculations do not change if
`a` and `b` are swapped, so that such sums get the same rows.
-/
def carryAndOverflow (a b : RV32.Reg) : List RV32.Instr :=
  [ -- two of `a`, `b` and "the sum is zero here" are true
    .reg .and 22#5 a b, .reg .or 23#5 a b, .imm .xor 24#5 21#5 0xffffffff#32, .reg .and 23#5 23#5 24#5,
    .reg .or 19#5 22#5 23#5,
    -- the sum has another sign than both `a` and `b`
    .reg .xor 22#5 a 21#5, .reg .xor 23#5 b 21#5, .reg .and 20#5 22#5 23#5 ]

/-- Whether an instruction takes the C flag in. -/
def readsCarry : Instr → Bool
  | .adcs .. | .sbcs .. => true
  | _ => false

/--
The calculations that extend or reverse the bytes of register `m` into register `d`. The parts are built on the
way, so that `d` and `m` can be the same register.
-/
def byteCalculations : ByteOp → RV32.Reg → RV32.Reg → List RV32.Instr
  | .sxth, d, m => [.imm .sll 21#5 m 16#32, .imm .sra d 21#5 16#32]
  | .sxtb, d, m => [.imm .sll 21#5 m 24#32, .imm .sra d 21#5 24#32]
  | .uxth, d, m => [.imm .and d m 0xffff#32]
  | .uxtb, d, m => [.imm .and d m 0xff#32]
  | .rev, d, m =>
    [ .imm .sll 21#5 m 24#32,
      .imm .and 22#5 m 0xff00#32, .imm .sll 22#5 22#5 8#32,
      .imm .srl 23#5 m 8#32, .imm .and 23#5 23#5 0xff00#32,
      .imm .srl 24#5 m 24#32,
      .reg .or 21#5 21#5 22#5, .reg .or 21#5 21#5 23#5, .reg .or d 21#5 24#5 ]
  | .rev16, d, m =>
    [ .imm .srl 21#5 m 8#32, .imm .and 21#5 21#5 0x00ff00ff#32,
      .imm .sll 22#5 m 8#32, .imm .and 22#5 22#5 0xff00ff00#32,
      .reg .or d 21#5 22#5 ]
  | .revsh, d, m =>
    [ .imm .sll 21#5 m 24#32, .imm .sra 21#5 21#5 16#32,
      .imm .srl 22#5 m 8#32, .imm .and 22#5 22#5 0xff#32,
      .reg .or d 21#5 22#5 ]

/-- A write to `sp` clears its lowest two bits. -/
def alignSp (d : Reg) : List RV32.Instr :=
  if d.val = 13 then [.imm .and (place d) (place d) 0xfffffffc#32] else []

/--
The calculations that an instruction does. The flags are left out if nobody asks for them. An instruction that
takes C in asks for them, and has no calculations without them.
-/
def translate (flags : Bool) : Instr → List RV32.Instr
  | .adds d n m =>
    let (d, n, m) := (place (low d), place (low n), place (low m))
    [.reg .add 21#5 n m] ++ (if flags then carryAndOverflow n m ++ signAndZero 21#5 else []) ++
      [.reg .or d 21#5 0#5]
  | .subs d n m =>
    let (d, n, m) := (place (low d), place (low n), place (low m))
    [.reg .sub 21#5 n m] ++ (if flags then
        .imm .xor 25#5 m 0xffffffff#32 :: carryAndOverflow n 25#5 ++ signAndZero 21#5 else []) ++
      [.reg .or d 21#5 0#5]
  | .adcs d m =>
    let (d, m) := (place (low d), place (low m))
    if flags then [.imm .srl 28#5 19#5 31#32, .reg .add 21#5 d m, .reg .add 21#5 21#5 28#5] ++
      carryAndOverflow d m ++ signAndZero 21#5 ++ [.reg .or d 21#5 0#5] else []
  | .sbcs d m =>
    let (d, m) := (place (low d), place (low m))
    if flags then [.imm .srl 28#5 19#5 31#32, .imm .xor 25#5 m 0xffffffff#32, .reg .add 21#5 d 25#5,
      .reg .add 21#5 21#5 28#5] ++ carryAndOverflow d 25#5 ++ signAndZero 21#5 ++ [.reg .or d 21#5 0#5] else []
  | .movs d value =>
    .lui (place (low d)) (value.setWidth 32) :: if flags then signAndZero (place (low d)) else []
  | .ands d m =>
    .reg .and (place (low d)) (place (low d)) (place (low m)) ::
      if flags then signAndZero (place (low d)) else []
  | .eors d m =>
    .reg .xor (place (low d)) (place (low d)) (place (low m)) ::
      if flags then signAndZero (place (low d)) else []
  | .orrs d m =>
    .reg .or (place (low d)) (place (low d)) (place (low m)) ::
      if flags then signAndZero (place (low d)) else []
  | .bics d m =>
    [.imm .xor 21#5 (place (low m)) 0xffffffff#32,
     .reg .and (place (low d)) (place (low d)) 21#5] ++
      if flags then signAndZero (place (low d)) else []
  | .mvns d m =>
    .imm .xor (place (low d)) (place (low m)) 0xffffffff#32 ::
      if flags then signAndZero (place (low d)) else []
  | .lsls d m =>
    let (d, m) := (place (low d), place (low m))
    [ .imm .and 22#5 m 255#32,
      .reg .sll 21#5 d m, .imm .sltu 23#5 22#5 32#32, .reg .sub 23#5 0#5 23#5, .reg .and 21#5 21#5 23#5 ] ++
    (if flags then [
      .imm .add 25#5 22#5 0xffffffff#32, .imm .add 26#5 22#5 0xffffffdf#32,
      .reg .sll 24#5 d 25#5,
      .reg .xor 26#5 25#5 26#5, .reg .and 26#5 26#5 24#5, .reg .and 25#5 25#5 19#5,
      .reg .or 19#5 25#5 26#5 ] ++ signAndZero 21#5 else []) ++ [.reg .or d 21#5 0#5]
  | .asrs d m =>
    let (d, m) := (place (low d), place (low m))
    [ .imm .and 22#5 m 255#32,
      .imm .sltu 23#5 22#5 32#32, .imm .add 23#5 23#5 0xffffffff#32,
      .reg .or 24#5 23#5 m, .reg .sra 21#5 d 24#5 ] ++
    (if flags then [
      .imm .add 25#5 22#5 0xffffffff#32, .reg .or 26#5 25#5 23#5,
      .reg .sra 26#5 d 26#5, .imm .sll 26#5 26#5 31#32,
      .reg .and 24#5 25#5 19#5, .imm .xor 25#5 25#5 0xffffffff#32,
      .reg .and 25#5 25#5 26#5, .reg .or 19#5 24#5 25#5 ] ++ signAndZero 21#5 else []) ++
    [.reg .or d 21#5 0#5]
  | .rors d m =>
    let (d, m) := (place (low d), place (low m))
    [ .reg .srl 21#5 d m, .reg .sub 24#5 0#5 m, .reg .sll 24#5 d 24#5, .reg .or 21#5 21#5 24#5 ] ++
    (if flags then [
      .imm .and 22#5 m 255#32, .imm .add 25#5 22#5 0xffffffff#32, .reg .and 24#5 25#5 19#5,
      .imm .xor 25#5 25#5 0xffffffff#32, .reg .and 25#5 25#5 21#5, .reg .or 19#5 24#5 25#5 ] ++
      signAndZero 21#5 else []) ++ [.reg .or d 21#5 0#5]
  | .lsrs d m =>
    let (d, m) := (place (low d), place (low m))
    [ .imm .and 22#5 m 255#32,
      -- a shift by the lowest five bits, and only zeros if the amount is 32 or more
      .reg .srl 21#5 d m, .imm .sltu 23#5 22#5 32#32, .reg .sub 23#5 0#5 23#5, .reg .and 21#5 21#5 23#5 ] ++
    (if flags then [
      -- the highest bit of 24 is the last one that was shifted out, if the amount is from 1 to 32
      .reg .sub 24#5 0#5 m, .reg .sll 24#5 d 24#5,
      -- the highest bit of 25 says that the amount is 0, and that of 26 that it is 32 at most
      .imm .add 25#5 22#5 0xffffffff#32, .imm .add 26#5 22#5 0xffffffdf#32,
      .reg .xor 26#5 25#5 26#5, .reg .and 26#5 26#5 24#5, .reg .and 25#5 25#5 19#5,
      .reg .or 19#5 25#5 26#5 ] ++ signAndZero 21#5 else []) ++
    [.reg .or d 21#5 0#5]
  | .bytes op d m => byteCalculations op (place (low d)) (place (low m))
  | .addsConst d n value =>
    let (d, n, m) := (place (low d), place (low n), 27#5)
    [.lui m (value.setWidth 32), .reg .add 21#5 n m] ++
      (if flags then carryAndOverflow n m ++ signAndZero 21#5 else []) ++ [.reg .or d 21#5 0#5]
  | .subsConst d n value =>
    let (d, n, m) := (place (low d), place (low n), 27#5)
    [.lui m (value.setWidth 32), .reg .sub 21#5 n m] ++ (if flags then
      .imm .xor 25#5 m 0xffffffff#32 :: carryAndOverflow n 25#5 ++ signAndZero 21#5 else []) ++
      [.reg .or d 21#5 0#5]
  | .rsbs d n =>
    let (d, m) := (place (low d), place (low n))
    [.reg .sub 21#5 0#5 m] ++ (if flags then
      .imm .xor 25#5 m 0xffffffff#32 :: carryAndOverflow 0#5 25#5 ++ signAndZero 21#5 else []) ++
      [.reg .or d 21#5 0#5]
  | .lslsConst d m n =>
    let (d, m) := (place (low d), place (low m))
    [.imm .sll 21#5 m (.ofNat 32 n.toNat)] ++ (if flags then
      (if n = 0#5 then [] else [.imm .sll 19#5 m (.ofNat 32 (n.toNat - 1))]) ++
        signAndZero 21#5 else []) ++ [.reg .or d 21#5 0#5]
  | .lsrsConst d m amount =>
    let (d, m, n) := (place (low d), place (low m), rightAmount amount)
    [if n = 32 then .lui 21#5 0#32 else .imm .srl 21#5 m (.ofNat 32 n)] ++
      (if flags then .imm .sll 19#5 m (.ofNat 32 (32 - n)) :: signAndZero 21#5 else []) ++
      [.reg .or d 21#5 0#5]
  | .asrsConst d m amount =>
    let (d, m, n) := (place (low d), place (low m), rightAmount amount)
    [.imm .sra 21#5 m (.ofNat 32 (min n 31))] ++
      (if flags then .imm .sll 19#5 m (.ofNat 32 (32 - n)) :: signAndZero 21#5 else []) ++
      [.reg .or d 21#5 0#5]
  | .cmpConst n value =>
    let (n, m) := (place (low n), 27#5)
    if flags then [.lui m (value.setWidth 32), .reg .sub 21#5 n m,
      .imm .xor 25#5 m 0xffffffff#32] ++ carryAndOverflow n 25#5 ++ signAndZero 21#5 else []
  | .cmp n m =>
    let (n, m) := (place n, place m)
    if flags then [.reg .sub 21#5 n m, .imm .xor 25#5 m 0xffffffff#32] ++
      carryAndOverflow n 25#5 ++ signAndZero 21#5 else []
  | .cmn n m =>
    let (n, m) := (place (low n), place (low m))
    if flags then .reg .add 21#5 n m :: carryAndOverflow n m ++ signAndZero 21#5 else []
  | .tst n m =>
    if flags then .reg .and 21#5 (place (low n)) (place (low m)) :: signAndZero 21#5 else []
  | .mov d m => .reg .or (place d) (place m) 0#5 :: alignSp d
  | .add d m => .reg .add (place d) (place d) (place m) :: alignSp d
  | .nop | .ldrPc .. | .branch .. | .jump .. | .bx .. => []

/-- Leaves of each flag's register only the bit that is the flag, so that whole registers can be compared. -/
def onlyFlags : List RV32.Instr :=
  [Flag.n, .z, .c, .v].map fun f => .imm .and (flagPlace f) (flagPlace f) (flagWord f true)

/--
The calculations of the Arm code `rest`, which starts at halfword `index` of `code`, up to its first return. `none`
means that there is none, that it is not `bx lr`, that a branch or an instruction that the model does not cover is
before it, or that one takes C in and the flags are left out. A load puts the word that it loads into its register.
-/
def calculations (flags : Bool) (code : List (BitVec 16)) (aligned : Bool) (index : Nat) :
    List (BitVec 16) → Option (List RV32.Instr)
  | [] => none
  | w :: rest =>
    match decode w with
    | none => none
    | some (.bx m) => if m = ⟨14, by decide⟩ then some (if flags then onlyFlags else []) else none
    | some (.branch ..) | some (.jump ..) => none
    | some (.ldrPc t offset) =>
      if aligned then match literal code index offset with
        | some v => (calculations flags code aligned (index + 1) rest).map (.lui (place (low t)) v :: ·)
        | none => none
      else none
    | some i =>
      if readsCarry i && !flags then none
      else (calculations flags code aligned (index + 1) rest).map (translate flags i ++ ·)

/-! ## Why this is right -/

/-- The registers hold what the Arm registers and, if they count, the flags hold. -/
structure Like (flags : Bool) (r : RV32.Regs) (s : State) : Prop where
  regs : ∀ i, RV32.read r (place i) = s.regs i
  flag : flags = true → ∀ f : Flag, (RV32.read r (flagPlace f)).getLsbD (flagBit f) = f.read s.flags

theorem read_write (r : RV32.Regs) (i j : RV32.Reg) (v : Word) :
    RV32.read (RV32.write r i v) j = if j = 0#5 then 0#32 else if j = i then v else RV32.read r j := by
  unfold RV32.read RV32.write
  split <;> rfl

theorem place_eq (i j : Reg) : (place i = place j) = (i = j) := by
  revert i j; decide +kernel

theorem place_low (i : Reg) (k : RV32.Reg) (h : 17 ≤ k.toNat) : (place i = k) = False := by
  refine eq_false fun e => ?_
  have := i.isLt
  subst e
  simp [place] at h
  omega

theorem low_place (i : Reg) (k : RV32.Reg) (h : 17 ≤ k.toNat) : (k = place i) = False := by
  rw [eq_comm (a := k), place_low i k h]

theorem place_ne_zero (i : Reg) : (place i = 0#5) = False := by
  revert i; decide +kernel

theorem sum_bit (a b : Word) : (a + b).getLsbD 31 =
    (a.getLsbD 31 ^^ b.getLsbD 31 ^^ (carries a b).getLsbD 31) := by
  simp only [carries, BitVec.getLsbD_xor]
  cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> cases (a + b).getLsbD 31 <;> rfl

/-- The carry out of a sum, from the highest bits. -/
theorem carry_bit (a b : Word) : (a + b).ult a =
    (a.getLsbD 31 && b.getLsbD 31 || (a.getLsbD 31 || b.getLsbD 31) && !(a + b).getLsbD 31) := by
  have hs := sum_bit b a
  rw [ult_bits, BitVec.add_comm a b, BitVec.add_sub_cancel, hs]
  cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> cases (carries b a).getLsbD 31 <;> rfl

/-- After a difference the carry says that nothing was borrowed. -/
theorem no_borrow_bit (a b : Word) : (!a.ult b) =
    (a.getLsbD 31 && !b.getLsbD 31 || (a.getLsbD 31 || !b.getLsbD 31) && !(a - b).getLsbD 31) := by
  have hs := sum_bit (a - b) b
  rw [BitVec.sub_add_cancel] at hs
  rw [ult_bits, hs]
  cases (a - b).getLsbD 31 <;> cases b.getLsbD 31 <;> cases (carries (a - b) b).getLsbD 31 <;> rfl

theorem sltu_one (v : Word) : (if v.ult 1#32 then 1#32 else 0#32).getLsbD 0 = (v == 0#32) := by
  have : v.ult 1#32 = (v == 0#32) := by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.ult, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat, ← BitVec.toNat_inj]
    omega
  rw [this]
  cases v == 0#32 <;> rfl

theorem amount_and (y : Word) : (y &&& 255#32).toNat = (y.extractLsb' 0 8).toNat := by
  simp only [BitVec.toNat_and, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.and_two_pow_sub_one_eq_mod y.toNat 8

theorem five_and (y : Word) : (y &&& 31#32).toNat = y.toNat % 32 := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod y.toNat 5

theorem amount_mod (y : Word) : (y.extractLsb' 0 8).toNat = y.toNat % 256 := by
  simp [BitVec.extractLsb'_toNat]

/-- A shift by the lowest eight bits. -/
theorem shift_result (x y : Word) :
    (x >>> (y &&& 31#32)) &&& (0#32 - if (y &&& 255#32).ult 32#32 then 1#32 else 0#32) =
      x >>> (y.extractLsb' 0 8).toNat := by
  have hn := amount_mod y
  rw [BitVec.ult, amount_and, BitVec.ushiftRight_eq', five_and, hn]
  by_cases h : y.toNat % 256 < 32
  · have : y.toNat % 32 = y.toNat % 256 := by omega
    have ones : (0#32 - 1#32) = BitVec.allOnes 32 := by decide
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h, this, decide_true, ↓reduceIte, ones]
    exact BitVec.and_allOnes
  · have : x >>> (y.toNat % 256) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      refine Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, this]

/-- A left shift by the lowest eight bits. -/
theorem left_result (x y : Word) :
    (x <<< (y &&& 31#32)) &&& (0#32 - if (y &&& 255#32).ult 32#32 then 1#32 else 0#32) =
      x <<< (y.extractLsb' 0 8).toNat := by
  have hn := amount_mod y
  rw [BitVec.ult, amount_and, BitVec.shiftLeft_eq', five_and, hn]
  by_cases h : y.toNat % 256 < 32
  · have heq : y.toNat % 32 = y.toNat % 256 := by omega
    have ones : (0#32 - 1#32) = BitVec.allOnes 32 := by decide
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h, heq, decide_true, ↓reduceIte, ones]
    exact BitVec.and_allOnes
  · have hz : x <<< (y.toNat % 256) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hi : i < 32
      · simp [hi, show ¬ y.toNat % 256 ≤ i by omega]
      · simp [hi]
    simp [h, hz]

/-- The highest bit after subtracting `k` from a small number says whether it was less than `k`. -/
theorem below_bit (y : Word) (k : Nat) (hk : k ≤ 256) (c : Word) (hc : c.toNat = 2 ^ 32 - k) (h0 : 0 < k) :
    ((y &&& 255#32) + c).getLsbD 31 = decide ((y.extractLsb' 0 8).toNat < k) := by
  have hn := (y.extractLsb' 0 8).isLt
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, BitVec.toNat_add, amount_and, hc]
  simp only [decide_eq_decide]
  omega

/-- The last bit that is shifted out, if the amount is from 1 to 32. -/
theorem last_out (x y : Word) (h0 : (y.extractLsb' 0 8).toNat ≠ 0) (h : (y.extractLsb' 0 8).toNat ≤ 32) :
    (x <<< ((0#32 - y) &&& 31#32)).getLsbD 31 = x.getLsbD ((y.extractLsb' 0 8).toNat - 1) := by
  have hn := amount_mod y
  have hy := y.isLt
  have e : 31 - (0#32 - y).toNat % 32 = (y.extractLsb' 0 8).toNat - 1 := by
    rw [hn] at h0 h ⊢
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
    omega
  rw [BitVec.shiftLeft_eq', five_and, BitVec.getLsbD_shiftLeft, e]
  have : (0#32 - y).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [decide_eq_true (by decide : 31 < 32), decide_eq_false (by omega), Bool.not_false, Bool.true_and,
    Bool.true_and]

/-- The last bit shifted out by a nonzero left shift of at most 32 bits. -/
theorem left_out (x y : Word) (h0 : (y.extractLsb' 0 8).toNat ≠ 0)
    (h : (y.extractLsb' 0 8).toNat ≤ 32) :
    (x <<< (((y &&& 255#32) + 0xffffffff#32) &&& 31#32)).getLsbD 31 =
      x.getLsbD (32 - (y.extractLsb' 0 8).toNat) := by
  have hn := (y.extractLsb' 0 8).isLt
  have e : 31 - ((y &&& 255#32) + 0xffffffff#32).toNat % 32 =
      32 - (y.extractLsb' 0 8).toNat := by
    rw [BitVec.toNat_add, amount_and]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
    generalize (y.extractLsb' 0 8).toNat = n at *
    have hsub : (n + 4294967295) % 4294967296 = n - 1 := by
      rw [Nat.mod_eq_sub_mod (by omega : 4294967296 ≤ n + 4294967295)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.shiftLeft_eq', five_and, BitVec.getLsbD_shiftLeft, e]
  have : ((y &&& 255#32) + 0xffffffff#32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [decide_eq_true (by decide : 31 < 32), decide_eq_false (by omega), Bool.not_false, Bool.true_and,
    Bool.true_and]

/-- Shifting a signed word by 31 or more fills it with its sign. -/
theorem signed_saturate (x : Word) (n : Nat) (h : 31 ≤ n) :
    x.sshiftRight 31 = x.sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_sshiftRight]
  by_cases hi : i = 0
  · subst i
    simp only [Nat.add_zero]
    by_cases hn : n = 31
    · subst n; simp
    · simp [show ¬ n < 32 by omega, BitVec.msb_eq_getLsbD_last]
  · by_cases hb : 32 ≤ i
    · simp [hb]
    · simp [show ¬ 31 + i < 32 by omega, show ¬ n + i < 32 by omega]

/-- A signed register shift uses the lowest eight amount bits and saturates at 31. -/
theorem signed_result (x y : Word) :
    x.sshiftRight' ((((if (y &&& 255#32).ult 32#32 then 1#32 else 0#32) + 0xffffffff#32) ||| y) &&&
      31#32) = x.sshiftRight (y.extractLsb' 0 8).toNat := by
  have hn := amount_mod y
  rw [BitVec.ult, amount_and, BitVec.toNat_ofNat]
  by_cases h : (y.extractLsb' 0 8).toNat < 32
  · simp only [show 32 % 2 ^ 32 = 32 by decide, h, decide_true, ↓reduceIte]
    rw [show 1#32 + 0xffffffff#32 = 0#32 by decide, BitVec.zero_or,
      BitVec.sshiftRight_eq', five_and, hn]
    congr 1
    omega
  · simp only [show 32 % 2 ^ 32 = 32 by decide, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show 0#32 + 0xffffffff#32 = BitVec.allOnes 32 by decide, BitVec.allOnes_or,
      BitVec.sshiftRight_eq']
    have he : (BitVec.allOnes 32 &&& 31#32).toNat = 31 := by decide
    rw [he]
    exact signed_saturate x _ (by omega)

/-- The last bit shifted out by a nonzero signed shift. -/
theorem signed_out (x y : Word) (h0 : (y.extractLsb' 0 8).toNat ≠ 0) :
    (x.sshiftRight' ((((y &&& 255#32) + 0xffffffff#32) |||
      ((if (y &&& 255#32).ult 32#32 then 1#32 else 0#32) + 0xffffffff#32)) &&& 31#32)).getLsbD 0 =
      x.getLsbD (min (y.extractLsb' 0 8).toNat 32 - 1) := by
  have hn := (y.extractLsb' 0 8).isLt
  rw [BitVec.ult, amount_and, BitVec.toNat_ofNat]
  by_cases h : (y.extractLsb' 0 8).toNat < 32
  · simp only [show 32 % 2 ^ 32 = 32 by decide, h, decide_true, ↓reduceIte]
    rw [show 1#32 + 0xffffffff#32 = 0#32 by decide, BitVec.or_zero,
      BitVec.sshiftRight_eq', five_and, BitVec.getLsbD_sshiftRight]
    have he : ((y &&& 255#32) + 0xffffffff#32).toNat % 32 =
        (y.extractLsb' 0 8).toNat - 1 := by
      rw [BitVec.toNat_add, amount_and]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
      generalize (y.extractLsb' 0 8).toNat = n at *
      rw [Nat.mod_eq_sub_mod (by omega : 4294967296 ≤ n + 4294967295),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [he]
    simp only [Nat.add_zero, Nat.reduceLeDiff, decide_false, Bool.not_false, Bool.true_and]
    rw [Nat.min_eq_left (by omega : (y.extractLsb' 0 8).toNat ≤ 32),
      ite_eq_left (by omega : (y.extractLsb' 0 8).toNat - 1 < 32)]
  · simp only [show 32 % 2 ^ 32 = 32 by decide, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show 0#32 + 0xffffffff#32 = BitVec.allOnes 32 by decide, BitVec.or_allOnes,
      BitVec.sshiftRight_eq']
    have he : (BitVec.allOnes 32 &&& 31#32).toNat = 31 := by decide
    rw [he, BitVec.getLsbD_sshiftRight]
    simp only [Nat.add_zero, Nat.reduceLeDiff, decide_false, Bool.not_false, Bool.true_and,
      Nat.reduceLT, ↓reduceIte]
    rw [Nat.min_eq_right (by omega : 32 ≤ (y.extractLsb' 0 8).toNat)]

/-- A register rotation uses the same low five amount bits as two opposite shifts. -/
theorem rotate_result (x y : Word) :
    x >>> (y &&& 31#32) ||| x <<< ((0#32 - y) &&& 31#32) =
      x.rotateRight (y.extractLsb' 0 8).toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', five_and, five_and, amount_mod, BitVec.rotateRight_def]
  have hy := y.isLt
  have hr : y.toNat % 256 % 32 = y.toNat % 32 := by omega
  rw [hr]
  by_cases hz : y.toNat % 32 = 0
  · have hs : (0#32 - y).toNat % 32 = 0 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
      omega
    rw [hs, hz]
    simp [BitVec.shiftLeft_eq_zero]
  · have hs : (0#32 - y).toNat % 32 = 32 - y.toNat % 32 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
      omega
    rw [hs]

/-- Carry from a register left shift, preserving the old carry for a zero amount. -/
theorem left_carry (x y c : Word) (old : Bool) (hc : c.getLsbD 31 = old) :
    (((y &&& 255#32) + 0xffffffff#32) &&& c |||
      (((y &&& 255#32) + 0xffffffff#32) ^^^ ((y &&& 255#32) + 0xffffffdf#32)) &&&
        (x <<< (((y &&& 255#32) + 0xffffffff#32) &&& 31#32))).getLsbD 31 =
      if (y.extractLsb' 0 8).toNat = 0 then old
      else if (y.extractLsb' 0 8).toNat ≤ 32 then x.getLsbD (32 - (y.extractLsb' 0 8).toNat) else false := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, hc,
    below_bit y 1 (by decide) 0xffffffff#32 (by decide) (by decide),
    below_bit y 33 (by decide) 0xffffffdf#32 (by decide) (by decide)]
  have last := left_out x y
  generalize (y.extractLsb' 0 8).toNat = n at last ⊢
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte, Nat.zero_lt_succ, decide_true, Bool.true_xor, Bool.not_true,
      Bool.true_and, Bool.false_and, Bool.or_false]
  · by_cases h : n ≤ 32
    · rw [last h0 h]
      simp only [h0, h, show ¬ n < 1 by omega, show n < 33 by omega, decide_false, decide_true,
        ↓reduceIte, Bool.false_xor, Bool.true_and, Bool.false_and, Bool.false_or]
    · simp only [h0, h, show ¬ n < 1 by omega, show ¬ n < 33 by omega, decide_false, ↓reduceIte,
        Bool.false_xor, Bool.false_and, Bool.false_or]

/-- Carry from a register rotation. -/
theorem rotate_carry (x y c : Word) (old : Bool) (hc : c.getLsbD 31 = old) :
    (((y &&& 255#32) + 0xffffffff#32) &&& c |||
      ~~~((y &&& 255#32) + 0xffffffff#32) &&&
        (x >>> (y &&& 31#32) ||| x <<< ((0#32 - y) &&& 31#32))).getLsbD 31 =
      if (y.extractLsb' 0 8).toNat = 0 then old else (x.rotateRight (y.extractLsb' 0 8).toNat).getLsbD 31 := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hc,
    below_bit y 1 (by decide) 0xffffffff#32 (by decide) (by decide), rotate_result]
  generalize (y.extractLsb' 0 8).toNat = n
  by_cases h : n = 0 <;> simp [h]

/-- Carry from a register signed shift. -/
theorem signed_carry (x y c : Word) (old : Bool) (hc : c.getLsbD 31 = old) :
    (((y &&& 255#32) + 0xffffffff#32) &&& c |||
      ~~~((y &&& 255#32) + 0xffffffff#32) &&&
      ((x.sshiftRight' ((((y &&& 255#32) + 0xffffffff#32) |||
        ((if (y &&& 255#32).ult 32#32 then 1#32 else 0#32) + 0xffffffff#32)) &&& 31#32)) <<<
        (31#32 &&& 31#32))).getLsbD 31 =
      if (y.extractLsb' 0 8).toNat = 0 then old else x.getLsbD (min (y.extractLsb' 0 8).toNat 32 - 1) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    below_bit y 1 (by decide) 0xffffffff#32 (by decide) (by decide), hc]
  have hs (v : Word) : (v <<< 31).getLsbD 31 = v.getLsbD 0 := by
    simp
  simp only [BitVec.reduceAnd, BitVec.shiftLeft_eq', BitVec.reduceToNat]
  rw [hs]
  have last := signed_out x y
  generalize (y.extractLsb' 0 8).toNat = n at last ⊢
  by_cases h : n = 0
  · simp only [h, ↓reduceIte, Nat.zero_lt_succ, Nat.reduceLT, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.or_false]
  · rw [last h]
    simp only [h, ↓reduceIte, show ¬ n < 1 by omega, Nat.reduceLT, decide_true, decide_false,
      Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_or]

theorem shift_carry (x y c : Word) (old : Bool) (hc : c.getLsbD 31 = old) :
    (((y &&& 255#32) + 0xffffffff#32) &&& c |||
      (((y &&& 255#32) + 0xffffffff#32) ^^^ ((y &&& 255#32) + 0xffffffdf#32)) &&&
        (x <<< ((0#32 - y) &&& 31#32))).getLsbD 31 =
      if (y.extractLsb' 0 8).toNat = 0 then old
      else if (y.extractLsb' 0 8).toNat ≤ 32 then x.getLsbD ((y.extractLsb' 0 8).toNat - 1) else false := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, hc,
    below_bit y 1 (by decide) 0xffffffff#32 (by decide) (by decide),
    below_bit y 33 (by decide) 0xffffffdf#32 (by decide) (by decide)]
  have last := last_out x y
  generalize (y.extractLsb' 0 8).toNat = n at last ⊢
  by_cases h0 : n = 0
  · simp [h0]
  · by_cases h : n ≤ 32
    · rw [last h0 h]
      simp [h0, h, show n < 33 by omega]
    · simp [h0, h, show ¬ n < 33 by omega]

theorem const_masked (n : Nat) (h : n < 32) : (BitVec.ofNat 32 n &&& 31#32).toNat = n := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  rw [Nat.and_two_pow_sub_one_eq_mod n 5]
  exact Nat.mod_eq_of_lt h

theorem const_left (x : Word) (n : Nat) (h : n < 32) : x <<< (BitVec.ofNat 32 n &&& 31#32) = x <<< n := by
  rw [BitVec.shiftLeft_eq', const_masked n h]

theorem const_right (x : Word) (n : Nat) (h : n < 32) : x >>> (BitVec.ofNat 32 n &&& 31#32) = x >>> n := by
  rw [BitVec.ushiftRight_eq', const_masked n h]

theorem const_signed (x : Word) (n : Nat) (h : n ≤ 32) :
    x.sshiftRight' (BitVec.ofNat 32 (min n 31) &&& 31#32) = x.sshiftRight n := by
  rw [BitVec.sshiftRight_eq', const_masked _ (by omega)]
  by_cases hn : n ≤ 31
  · simp [Nat.min_eq_left hn]
  · have hn32 : n = 32 := by omega
    subst n
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.getLsbD_sshiftRight]
    simp only [show min 32 31 = 31 by decide]
    by_cases hi : i = 0
    · subst i
      simp [BitVec.msb_eq_getLsbD_last]
    · simp only [show ¬ 31 + i < 32 by omega, show ¬ 32 + i < 32 by omega, ↓reduceIte, implies_true]

theorem const_out (x : Word) (n : Nat) (h : 1 ≤ n) (h2 : n ≤ 32) :
    (x <<< (BitVec.ofNat 32 (32 - n) &&& 31#32)).getLsbD 31 = x.getLsbD (n - 1) := by
  rw [const_left _ _ (by omega), BitVec.getLsbD_shiftLeft]
  simp only [show 31 < 32 by omega, decide_true, Bool.true_and]
  have : ¬ 31 < 32 - n := by omega
  simp only [this, decide_false, Bool.not_false, Bool.true_and]
  congr 1 <;> omega

theorem const_outLeft (x : Word) (n : Nat) (h : 1 ≤ n) (h2 : n < 32) :
    (x <<< (BitVec.ofNat 32 (n - 1) &&& 31#32)).getLsbD 31 = x.getLsbD (32 - n) := by
  rw [const_left _ _ (by omega), BitVec.getLsbD_shiftLeft]
  simp only [show 31 < 32 by omega, decide_true, Bool.true_and]
  have : ¬ 31 < n - 1 := by omega
  simp only [this, decide_false, Bool.not_false, Bool.true_and]
  congr 1 <;> omega

theorem right_bound (n : BitVec 5) : rightAmount n ≤ 32 := by
  have hn := n.isLt
  unfold rightAmount
  split <;> omega

theorem getLsbD_ones (i : Nat) : (0xffffffff#32).getLsbD i = decide (i < 32) :=
  BitVec.getLsbD_allOnes (v := 32)

theorem invert_word (v : Word) : v ^^^ 0xffffffff#32 = ~~~v := by
  rw [show (0xffffffff#32) = BitVec.allOnes 32 by decide, BitVec.xor_allOnes]

theorem read_zero (r : RV32.Regs) : RV32.read r 0#5 = 0#32 := by rfl

/-- Which of four joined bytes a bit is from. -/
theorem joined_bytes (a b c d : BitVec 8) (i : Nat) : BitVec.getLsbD (w := 32) (a ++ b ++ c ++ d) i =
    if i < 8 then d.getLsbD i else if i < 16 then c.getLsbD (i - 8) else if i < 24 then b.getLsbD (i - 16)
    else a.getLsbD (i - 24) := by
  change (a ++ b ++ c ++ d).getLsbD i = _
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h1 : i < 8
  · simp [h1]
  by_cases h2 : i < 16
  · simp [h1, h2, show i - 8 < 8 by omega]
  by_cases h3 : i < 24
  · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega, Nat.sub_sub]
  · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, Nat.sub_sub]

/-- Which of two joined bytes a bit is from. -/
theorem joined_pair (a b : BitVec 8) (i : Nat) : BitVec.getLsbD (w := 16) (a ++ b) i =
    if i < 8 then b.getLsbD i else a.getLsbD (i - 8) := by
  change (a ++ b).getLsbD i = _
  rw [BitVec.getLsbD_append]

/-- One bit of a word is compared at a time. -/
macro "each_bit" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 32 (cases i with
    | zero =>
      try rw [joined_bytes]
      try simp (config := { failIfUnchanged := false }) only [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
        Nat.reduceSub]
      try simp (config := { failIfUnchanged := false }) only [joined_pair]
      simp [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend, BitVec.getElem_append, BitVec.msb_append,
        BitVec.msb_eq_getLsbD_last, BitVec.getMsbD_eq_getLsbD]
    | succ i => ?_)
  omega))

theorem extend_half (x : Word) : (x <<< 16).sshiftRight 16 = ByteOp.eval x .sxth := by
  unfold ByteOp.eval; each_bit

theorem extend_byte (x : Word) : (x <<< 24).sshiftRight 24 = ByteOp.eval x .sxtb := by
  unfold ByteOp.eval; each_bit

theorem keep_half (x : Word) : x &&& 0xffff#32 = ByteOp.eval x .uxth := by
  unfold ByteOp.eval; each_bit

theorem keep_byte (x : Word) : x &&& 0xff#32 = ByteOp.eval x .uxtb := by
  unfold ByteOp.eval; each_bit

theorem reverse_word (x : Word) : x <<< 24 ||| (x &&& 0xff00#32) <<< 8 ||| (x >>> 8 &&& 0xff00#32) ||| x >>> 24 =
    ByteOp.eval x .rev := by
  unfold ByteOp.eval; each_bit

theorem reverse_halves (x : Word) : x >>> 8 &&& 0x00ff00ff#32 ||| x <<< 8 &&& 0xff00ff00#32 =
    ByteOp.eval x .rev16 := by
  unfold ByteOp.eval; each_bit

theorem reverse_signed (x : Word) : (x <<< 24).sshiftRight 16 ||| (x >>> 8 &&& 0xff#32) =
    ByteOp.eval x .revsh := by
  unfold ByteOp.eval; each_bit

/-- `reverse_signed` as it reads once its low byte is known to be `uxtb` of the shifted word. -/
theorem reverse_signed_byte (x : Word) : (x <<< 24).sshiftRight 16 ||| ByteOp.eval (x >>> 8) .uxtb =
    ByteOp.eval x .revsh := by
  rw [← keep_byte]; exact reverse_signed x

/-- What the registers hold after some calculations. -/
macro "calculate" : tactic => `(tactic| simp only [translate, signAndZero, carryAndOverflow, List.foldl_cons,
  List.foldl_nil, List.cons_append, List.nil_append, RV32.exec, read_write, read_zero, place_eq, place_low, low_place,
  place_ne_zero, RV32.Op.eval, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, BitVec.reduceToNat, BitVec.reduceEq,
  Nat.reduceLeDiff, BitVec.or_zero, BitVec.xor_allOnes])

/-- The C flag as a number, from the highest bit of its register. -/
theorem top_bit (x : Word) : x >>> 31#32 = BitVec.ofNat 32 (x.getLsbD 31).toNat := by
  rw [BitVec.ushiftRight_eq', show (31#32).toNat = 31 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight]
  cases i with
  | zero => cases x.getLsbD 31 <;> rfl
  | succ i =>
    rw [BitVec.getLsbD_of_ge x _ (by omega)]
    cases x.getLsbD 31
    · exact (BitVec.getLsbD_zero).symm
    · exact (BitVec.getLsbD_one.trans (by simp)).symm

/-- The carry out of a sum with a carry in, from the highest bits. -/
theorem carry_in_bit (a b : Word) (c : Bool) : decide (2 ^ 32 ≤ a.toNat + b.toNat + c.toNat) =
    (a.getLsbD 31 && b.getLsbD 31 ||
      (a.getLsbD 31 || b.getLsbD 31) && !(a + b + BitVec.ofNat 32 c.toNat).getLsbD 31) := by
  have out : decide (2 ^ 32 ≤ a.toNat + b.toNat + c.toNat) = BitVec.carry 32 a b c := by
    simp only [BitVec.carry, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, ge_iff_le]
  have word : BitVec.ofNat 32 c.toNat = (BitVec.ofBool c).setWidth 32 := by cases c <;> rfl
  rw [out, word, BitVec.carry_succ 31, BitVec.getLsbD_add_add_bool (by decide)]
  cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> cases BitVec.carry 31 a b c <;> rfl

/-- A write as `mov` and `add` do it, with `sp` aligned afterwards. Registers from 17 on stay as they were. -/
theorem put_like {r : RV32.Regs} {regs : Regs} (h : ∀ i, RV32.read r (place i) = regs i) (d : Reg) (v : Word) :
    (∀ j, RV32.read ((alignSp d).foldl RV32.exec (RV32.write r (place d) v)) (place j) = put regs d v j) ∧
      ∀ k : RV32.Reg, 17 ≤ k.toNat →
        RV32.read ((alignSp d).foldl RV32.exec (RV32.write r (place d) v)) k = RV32.read r k := by
  have low (k : RV32.Reg) (hk : 17 ≤ k.toNat) : (k = 0#5) = False := eq_false fun e => by subst e; simp at hk
  unfold alignSp put write
  by_cases hd : d.val = 13
  · simp only [hd, ↓reduceIte, List.foldl_cons, List.foldl_nil, RV32.exec, read_write, place_eq, place_ne_zero,
      RV32.Op.eval]
    refine ⟨fun j => ?_, fun k hk => ?_⟩
    · by_cases hj : j = d <;> simp [hj, h]
    · simp [low k hk, low_place _ k hk]
  · simp only [hd, ↓reduceIte, List.foldl_nil, read_write, place_eq, place_ne_zero]
    refine ⟨fun j => ?_, fun k hk => ?_⟩
    · by_cases hj : j = d <;> simp [hj, h]
    · simp [low k hk, low_place _ k hk]

set_option maxRecDepth 4096 in
/-- An instruction does what its calculations do. -/
theorem translate_like {flags : Bool} {r : RV32.Regs} {s : State} (h : Like flags r s) (i : Instr)
    (asked : readsCarry i = true → flags = true) :
    Like flags ((translate flags i).foldl RV32.exec r) (exec s i) := by
  have regs := h.regs
  refine ⟨fun j => ?_, fun hf f => ?_⟩
  · cases flags <;> cases i <;> calculate <;>
      simp only [regs, exec, write, arithmetic, shift, registerAmount, shift_result, left_result, signed_result,
        rotate_result, invert_word, Bool.false_eq_true, ↓reduceIte]
    case false.bytes op d m | true.bytes op d m =>
      cases op <;> simp only [byteCalculations] <;> calculate <;>
        simp only [regs, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight_eq', BitVec.reduceAnd,
          BitVec.reduceToNat, extend_half, extend_byte, keep_half, keep_byte, reverse_word, reverse_halves,
          reverse_signed_byte]
    case false.mov d m | true.mov d m | false.add d m | true.add d m =>
      rw [(put_like regs d _).1 j]
    case false.adcs | false.sbcs => exact absurd (asked rfl) Bool.false_ne_true
    case true.adcs d m | true.sbcs d m =>
      have carry : (RV32.read r 19#5).getLsbD 31 = s.flags.c := h.flag rfl .c
      simp only [BitVec.reduceAnd, top_bit, carry, addWithCarry]
    case false.lslsConst d m n =>
      have hn := n.isLt
      simp only [const_left _ _ (by omega)]
    case true.lslsConst d m n =>
      have hn := n.isLt
      by_cases hz : n = 0#5
      all_goals simp only [hz, ↓reduceIte, List.nil_append] <;> calculate <;>
        try simp only [regs, const_left _ _ (by omega), BitVec.zero_and,
          BitVec.shiftLeft_zero, BitVec.shiftLeft_zero']
    case false.lsrsConst d m n | true.lsrsConst d m n =>
      have hn := n.isLt
      have hn32 : n.toNat ≠ 32 := by omega
      by_cases hz : n = 0#5
      all_goals simp only [rightAmount, hz, ↓reduceIte, hn32] <;>
        try calculate <;> try calculate
      all_goals simp only [regs, const_right _ n.toNat (by omega),
        BitVec.ushiftRight_eq_zero (x := s.regs (low m)) (n := 32) (by decide)]
    case false.asrsConst d m n | true.asrsConst d m n =>
      simp only [const_signed _ _ (right_bound n)]
  · subst hf
    have flag := h.flag rfl
    have carry : (RV32.read r 19#5).getLsbD 31 = s.flags.c := flag .c
    cases i <;> cases f <;> simp only [flagPlace, flagBit] <;> calculate <;>
      simp only [regs, exec, arithmetic, addWithCarry, shift, registerAmount, nz, Flag.read, shift_result,
        left_result, signed_result, rotate_result, sltu_one, BitVec.reduceAnd, top_bit, carry,
        Bool.false_eq_true, ↓reduceIte]
    case bytes.n op d m | bytes.z op d m | bytes.c op d m | bytes.v op d m =>
      cases op <;> simp only [byteCalculations] <;> calculate <;>
        first
        | simpa only [flagPlace, flagBit, Flag.read] using flag .n
        | simpa only [flagPlace, flagBit, Flag.read] using flag .z
        | simpa only [flagPlace, flagBit, Flag.read] using carry
        | simpa only [flagPlace, flagBit, Flag.read] using flag .v
    case mov.n d m | mov.z d m | mov.c d m | mov.v d m | add.n d m | add.z d m | add.c d m | add.v d m =>
      rw [(put_like regs d _).2 _ (by decide)]
      first
      | simpa only [flagPlace, flagBit, Flag.read] using flag .n
      | simpa only [flagPlace, flagBit, Flag.read] using flag .z
      | simpa only [flagPlace, flagBit, Flag.read] using carry
      | simpa only [flagPlace, flagBit, Flag.read] using flag .v
    case adds.c a b =>
      rw [carry_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case adds.v a b =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      generalize BitVec.getLsbD (_ + _) _ = c
      cases (s.regs (low a)).getLsbD 31 <;> cases (s.regs (low b)).getLsbD 31 <;> cases c <;> rfl
    case subs.c a b =>
      rw [no_borrow_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case subs.v a b =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT, decide_true]
      generalize BitVec.getLsbD (_ - _) _ = c
      cases (s.regs (low a)).getLsbD 31 <;> cases (s.regs (low b)).getLsbD 31 <;> cases c <;> rfl
    case addsConst.c =>
      rw [carry_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case addsConst.v _ n value =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      generalize BitVec.getLsbD (_ + _) _ = c
      cases (s.regs (low n)).getLsbD 31 <;> cases (value.setWidth 32).getLsbD 31 <;> cases c <;> rfl
    case subsConst.c =>
      rw [no_borrow_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case subsConst.v _ n value =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT, decide_true]
      generalize BitVec.getLsbD (_ - _) _ = c
      cases (s.regs (low n)).getLsbD 31 <;> cases (value.setWidth 32).getLsbD 31 <;> cases c <;> rfl
    case rsbs.c =>
      rw [no_borrow_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case rsbs.v _ n =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT, decide_true]
      generalize BitVec.getLsbD (_ - _) _ = c
      cases (s.regs (low n)).getLsbD 31 <;> cases c <;> rfl
    case adcs.c =>
      rw [carry_in_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case sbcs.c =>
      rw [carry_in_bit]
      simp only [invert_word, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, Nat.reduceLT,
        decide_true, Bool.true_and]
    case adcs.v a b =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      generalize BitVec.getLsbD (_ + _ + _) _ = c
      cases (s.regs (low a)).getLsbD 31 <;> cases (s.regs (low b)).getLsbD 31 <;> cases c <;> rfl
    case sbcs.v a b =>
      simp only [invert_word, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, Nat.reduceLT,
        decide_true, Bool.true_and]
      generalize BitVec.getLsbD (_ + _ + _) _ = c
      cases (s.regs (low a)).getLsbD 31 <;> cases (s.regs (low b)).getLsbD 31 <;> cases c <;> rfl
    case cmpConst.c | cmp.c =>
      rw [no_borrow_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case cmn.c =>
      rw [carry_bit]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT,
        decide_true, Bool.xor_true]
    case cmpConst.v n value =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT, decide_true]
      generalize BitVec.getLsbD (_ - _) _ = c
      cases (s.regs (low n)).getLsbD 31 <;> cases (value.setWidth 32).getLsbD 31 <;> cases c <;> rfl
    case cmp.v n m =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_ones, Nat.reduceLT, decide_true]
      generalize BitVec.getLsbD (_ - _) _ = c
      cases (s.regs n).getLsbD 31 <;> cases (s.regs m).getLsbD 31 <;> cases c <;> rfl
    case cmn.v n m =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      generalize BitVec.getLsbD (_ + _) _ = c
      cases (s.regs (low n)).getLsbD 31 <;> cases (s.regs (low m)).getLsbD 31 <;> cases c <;> rfl
    case lsrs.c => exact shift_carry _ _ _ _ carry
    case lsls.c => exact left_carry _ _ _ _ carry
    case rors.c d m =>
      simp only [invert_word]
      have hc := rotate_carry (s.regs (low d)) (s.regs (low m)) (RV32.read r 19#5) s.flags.c carry
      rw [rotate_result] at hc
      exact hc
    case asrs.c d m =>
      simp only [invert_word]
      exact signed_carry (s.regs (low d)) (s.regs (low m)) (RV32.read r 19#5) s.flags.c carry
    case lslsConst.n d m n | lslsConst.z d m n | lslsConst.c d m n | lslsConst.v d m n =>
      have hn := n.isLt
      have hzero : n.toNat = 0 ↔ n = 0#5 := by simp [← BitVec.toNat_inj]
      by_cases hz : n = 0#5
      · subst n
        simp only [↓reduceIte, BitVec.reduceToNat, List.nil_append]
        try calculate
        try calculate
        try simp only [sltu_one, BitVec.zero_and, BitVec.shiftLeft_zero, BitVec.shiftLeft_zero']
        all_goals first
          | simpa only [flagPlace, flagBit, Flag.read] using carry
          | simpa only [flagPlace, flagBit, Flag.read] using flag .v
      · have hp : 1 ≤ n.toNat := by have : n.toNat ≠ 0 := fun h => hz (hzero.mp h); omega
        simp only [hz, ↓reduceIte]
        try calculate
        try calculate
        try simp only [regs, const_left _ n.toNat (by omega), const_outLeft _ n.toNat hp (by omega),
          sltu_one, show n.toNat ≠ 0 by omega, show n.toNat ≤ 32 by omega]
          <;> try simp only [↓reduceIte]
          <;> try (simpa only [flagPlace, flagBit, Flag.read] using flag .v)
        try (simpa only [flagPlace, flagBit, Flag.read] using (flag .v))
      all_goals try simp only [↓reduceIte]
      all_goals first | simpa only [flagPlace, flagBit, Flag.read] using flag .v | assumption
    case lsrsConst.n d m n | lsrsConst.z d m n | lsrsConst.c d m n | lsrsConst.v d m n =>
      have hn := n.isLt
      have hn32 : n.toNat ≠ 32 := by omega
      have hzero : n.toNat = 0 ↔ n = 0#5 := by simp [← BitVec.toNat_inj]
      by_cases hz : n = 0#5
      · subst n
        simp only [rightAmount, ↓reduceIte]
        try calculate
        try calculate
        try simp only [regs, BitVec.ushiftRight_eq_zero (x := s.regs (low m)) (n := 32) (by decide),
          const_out _ 32 (by decide) (by decide)]
          <;> try simp only [↓reduceIte]
          <;> try (simpa only [flagPlace, flagBit, Flag.read] using flag .v)
        try (simpa only [flagPlace, flagBit, Flag.read] using (flag .v))
      · have hp : 1 ≤ n.toNat := by have : n.toNat ≠ 0 := fun h => hz (hzero.mp h); omega
        simp only [rightAmount, hz, ↓reduceIte, hn32]
        try calculate
        try calculate
        try simp only [regs, const_right _ n.toNat (by omega), const_out _ n.toNat hp (by omega),
          show n.toNat ≠ 0 by omega, show n.toNat ≤ 32 by omega]
          <;> try simp only [↓reduceIte]
          <;> try (simpa only [flagPlace, flagBit, Flag.read] using flag .v)
        try (simpa only [flagPlace, flagBit, Flag.read] using (flag .v))
      all_goals try simp only [↓reduceIte]
      all_goals first | simpa only [flagPlace, flagBit, Flag.read] using flag .v | assumption
    case asrsConst.n d m n | asrsConst.z d m n | asrsConst.c d m n | asrsConst.v d m n =>
      have hn := n.isLt
      have hp : 1 ≤ rightAmount n := by
        unfold rightAmount
        split
        · omega
        · rename_i h
          have h0 : n.toNat ≠ 0 := by
            intro h0
            apply h
            apply BitVec.eq_of_toNat_eq
            simpa using h0
          omega
      try simp only [const_signed _ _ (right_bound n),
        const_out _ (rightAmount n) hp (right_bound n),
        show rightAmount n ≠ 0 by omega, Nat.min_eq_left (right_bound n)]
          <;> try simp only [↓reduceIte]
          <;> try (simpa only [flagPlace, flagBit, Flag.read] using flag .v)
      try (simpa only [flagPlace, flagBit, Flag.read] using (flag .v))
      all_goals try simp only [↓reduceIte]
      all_goals first | simpa only [flagPlace, flagBit, Flag.read] using flag .v | assumption
    all_goals try simp only [↓reduceIte]
    all_goals try simp only [invert_word]
    all_goals first | exact flag .n | exact flag .z | exact flag .c | exact flag .v

/-- A load writes one register and leaves the flags. -/
theorem load_like {flags : Bool} {r : RV32.Regs} {s : State} (h : Like flags r s) (t : LowReg) (v : Word) :
    Like flags (RV32.exec r (.lui (place (low t)) v)) ⟨write s.regs (low t) v, s.flags⟩ := by
  refine ⟨fun j => ?_, fun hf f => ?_⟩
  · simp only [RV32.exec, read_write, place_ne_zero, place_eq, ↓reduceIte, write]
    by_cases hj : j = low t <;> simp [hj, h.regs]
  · have := h.flag hf f
    cases f <;> simpa only [RV32.exec, read_write, flagPlace,
      low_place _ _ (by decide : 17 ≤ (17#5 : RV32.Reg).toNat), low_place _ _ (by decide : 17 ≤ (18#5 : RV32.Reg).toNat),
      low_place _ _ (by decide : 17 ≤ (19#5 : RV32.Reg).toNat), low_place _ _ (by decide : 17 ≤ (20#5 : RV32.Reg).toNat),
      BitVec.reduceEq, ↓reduceIte, Flag.read] using this

/-- At the end the registers hold what the Arm registers hold, and each flag that counts is a whole number. -/
structure Ends (flags : Bool) (r : RV32.Regs) (s : State) : Prop where
  regs : ∀ i, RV32.read r (place i) = s.regs i
  flag : flags = true → ∀ f : Flag, RV32.read r (flagPlace f) = flagWord f (f.read s.flags)

theorem and_flagWord (f : Flag) (v : Word) : v &&& flagWord f true = flagWord f (v.getLsbD (flagBit f)) := by
  have (f : Flag) : flagWord f true = BitVec.twoPow 32 (flagBit f) := by cases f <;> decide
  rw [this, BitVec.and_twoPow, ← this]
  cases v.getLsbD (flagBit f) <;> rfl

theorem onlyFlags_ends {r : RV32.Regs} {s : State} (h : Like true r s) :
    Ends true (onlyFlags.foldl RV32.exec r) s := by
  refine ⟨fun j => ?_, fun _ f => ?_⟩
  · rw [← h.regs]
    simp only [onlyFlags, List.map_cons, List.map_nil, flagPlace]
    calculate
  · rw [← h.flag rfl f, ← and_flagWord]
    cases f <;> simp only [onlyFlags, List.map_cons, List.map_nil, flagPlace] <;> calculate

/-- The code returns, and the calculations end with what it returns with. The return address is the final `lr`
with its lowest bit cleared; `odd` says that the calculations end with an odd `lr`. -/
theorem calculations_run {flags aligned : Bool} {code rest : List (BitVec 16)} {is : List RV32.Instr}
    {index : Nat} {r : RV32.Regs} {s : State} (h : calculations flags code aligned index rest = some is)
    (there : code.drop index = rest) (like : Like flags r s)
    (odd : (RV32.read (is.foldl RV32.exec r) (place ⟨14, by decide⟩)).getLsbD 0 = true) :
    ∃ s', Returns code aligned ⟨s'.regs ⟨14, by decide⟩ &&& 0xfffffffe#32, s'⟩ index s ∧
      Ends flags (is.foldl RV32.exec r) s' := by
  induction rest generalizing index is r s with
  | nil => cases h
  | cons w rest ih =>
    have now : code[index]? = some w := by
      have := congrArg (·[0]?) there
      simpa using this
    unfold calculations at h
    split at h
    · cases h
    · rename_i m hw
      split at h
      case isFalse => cases h
      rename_i hm
      subst hm
      cases h
      have ends : Ends flags ((if flags then onlyFlags else []).foldl RV32.exec r) s := by
        cases flags with
        | false => exact ⟨like.regs, nofun⟩
        | true => exact onlyFlags_ends like
      rw [ends.regs] at odd
      exact ⟨s, .ret (by simp only [step, now, hw, Option.bind_some, odd, ↓reduceIte]), ends⟩
    · cases h
    · cases h
    · rename_i t offset hw
      split at h
      case isFalse => cases h
      rename_i al
      split at h
      case h_2 => cases h
      rename_i v hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨more, hm, rfl⟩ := h
      have next : code.drop (index + 1) = rest := by
        rw [← List.drop_drop, there]
        rfl
      rw [List.foldl_cons] at odd
      obtain ⟨s', run, ends⟩ := ih hm next (load_like like t v) odd
      refine ⟨s', .step ?_ run, by rwa [List.foldl_cons]⟩
      simp only [step, now, hw, Option.bind_some, al, hv, ↓reduceIte, Option.map_some]
    · rename_i i notReturn notBranch notJump notLoad hw
      split at h
      · cases h
      rename_i asked
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨more, hm, rfl⟩ := h
      have next : code.drop (index + 1) = rest := by
        rw [← List.drop_drop, there]
        rfl
      rw [List.foldl_append] at odd
      obtain ⟨s', run, ends⟩ := ih hm next (translate_like like i fun reads => by
        cases flags <;> simp_all) odd
      refine ⟨s', .step ?_ run, by rwa [List.foldl_append]⟩
      cases i with
      | bx m => exact absurd rfl (notReturn m)
      | branch c offset => exact absurd rfl (notBranch c offset)
      | jump offset => exact absurd rfl (notJump offset)
      | ldrPc t offset => exact absurd rfl (notLoad t offset)
      | _ => simp only [step, now, hw, Option.bind_some]

/-- The 32 registers for a state at the start. -/
def registers (s : State) : RV32.Regs := fun k =>
  if h : 2 ≤ k.toNat ∧ k.toNat - 2 < 15 then s.regs ⟨k.toNat - 2, h.2⟩
  else match k.toNat with
    | 17 => flagWord .n s.flags.n
    | 18 => flagWord .z s.flags.z
    | 19 => flagWord .c s.flags.c
    | 20 => flagWord .v s.flags.v
    | _ => 0#32

theorem read_registers (s : State) (i : Reg) : RV32.read (registers s) (place i) = s.regs i := by
  have : (place i).toNat = i.val + 2 := by
    have := i.isLt
    simp [place]
    omega
  simp [RV32.read, place_ne_zero, registers, this]

theorem registers_like (flags : Bool) (s : State) : Like flags (registers s) s := by
  refine ⟨read_registers s, fun _ f => ?_⟩
  cases f <;> simp only [flagPlace, flagBit, RV32.read, registers, Flag.read, BitVec.reduceEq,
    BitVec.reduceToNat, Nat.reduceSub, Nat.reduceLT, and_false, ↓reduceIte, ↓reduceDIte]
  · cases s.flags.n <;> rfl
  · cases s.flags.z <;> rfl
  · cases s.flags.c <;> rfl
  · cases s.flags.v <;> rfl

end Matchmark.Prove.Sat.Arm
