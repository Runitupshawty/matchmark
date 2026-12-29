/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Workshop
import Matchmark.Trusted.Judge
import Tests.Judge
import Tests.Samples

/-!
Two proofs about loops that run as many rounds as a register says, written by hand. Each uses a statement that is
true every time the loops are at their start, and the number of rounds that are left, so it holds for every length
that the claim allows. The judge has to accept both, and refuse each of them for a claim in which the code is a
little different.

The claims say "a buffer of any length" as closely as a claim can: a part of memory that holds the largest buffer,
and a condition that `a1`, the number of words, is below 2^30.
-/

namespace Tests.Loops

open Matchmark Matchmark.RV32 Matchmark.Prove Samples
open System (FilePath)

/-- What both claims assume: `a0` points to four-byte words, and `a1` says how many there are. -/
def assume : List Cond := [.multipleOf 10#5 4, .below 11#5 0x40000000#32]

/-- The largest buffer: 2^30 - 1 words from `a0` on, which the code may only read. -/
def buffer : List Part := [⟨10#5, 0#32, 4294967292, .read⟩]

/--
Adds up `a1` words from `a0` on, with a counter, and returns the sum in `a0`:

```
  li a2, 0; li a3, 0
loop:
  bgeu a3, a1, done; slli a4, a3, 2; add a4, a0, a4; lw a5, 0(a4)
  add a2, a2, a5; addi a3, a3, 1; j loop
done:
  mv a0, a2; ret
```
-/
def counter : List Encoded := [0x00000613#32, 0x00000693#32, 0x00b6fe63#32, 0x00269713#32, 0x00e50733#32,
  0x00072783#32, 0x00f60633#32, 0x00168693#32, 0xfe9ff06f#32, 0x00060513#32, 0x00008067#32]

/--
The same with a pointer that moves on by four bytes, until it is at the end:

```
  li a2, 0; slli a4, a1, 2; add a4, a0, a4
loop:
  beq a0, a4, done; lw a5, 0(a0); add a2, a2, a5; addi a0, a0, 4; j loop
done:
  mv a0, a2; ret
```
-/
def pointer : List Encoded := [0x00000613#32, 0x00259713#32, 0x00e50733#32, 0x00e50a63#32, 0x00052783#32,
  0x00f60633#32, 0x00450513#32, 0xff1ff06f#32, 0x00060513#32, 0x00008067#32]

/--
The same from the last word to the first:

```
  li a2, 0
loop:
  beqz a1, done; addi a1, a1, -1; slli a4, a1, 2; add a4, a0, a4; lw a5, 0(a4)
  add a2, a2, a5; j loop
done:
  mv a0, a2; ret
```
-/
def backward : List Encoded := [0x00000613#32, 0x00058e63#32, 0xfff58593#32, 0x00259713#32, 0x00e50733#32,
  0x00072783#32, 0x00f60633#32, 0xfe9ff06f#32, 0x00060513#32, 0x00008067#32]

/-- The loops with a counter and with a pointer in step. Only the sum in `a0` and the registers below `a2` count. -/
def inStep : Claim := ⟨counter, pointer, assume, [12#5, 13#5, 14#5, 15#5], buffer, []⟩

/-- The loop forward and the loop backward. `a1` does not count either, because the backward loop counts it down. -/
def forwardBackward : Claim := ⟨counter, backward, assume, [11#5, 12#5, 13#5, 14#5, 15#5], buffer, []⟩

/--
The proof for `inStep`. What connects the loops (`Holds`): the counter is `k`, the pointer is `a0 + 4 * k`, the end
of the right loop is `a0 + 4 * a1`, and both sums are the same. `Returns.together` takes it from round to round.
-/
def inStepProof : Draft where
  verdict := .equivalent
  imports := ["Matchmark.Prove.Loops"]
  lemmas := "open Matchmark.Prove

theorem l0 : claim.left[0]?.bind Encoded.decode = some (.imm .add 12#5 0#5 0#32) := by rfl
theorem l1 : claim.left[1]?.bind Encoded.decode = some (.imm .add 13#5 0#5 0#32) := by rfl
theorem l2 : claim.left[2]?.bind Encoded.decode = some (.branch .geu 13#5 11#5 28#32) := by rfl
theorem l3 : claim.left[3]?.bind Encoded.decode = some (.imm .sll 14#5 13#5 2#32) := by rfl
theorem l4 : claim.left[4]?.bind Encoded.decode = some (.reg .add 14#5 10#5 14#5) := by rfl
theorem l5 : claim.left[5]?.bind Encoded.decode = some (.load .word 15#5 14#5 0#32) := by rfl
theorem l6 : claim.left[6]?.bind Encoded.decode = some (.reg .add 12#5 12#5 15#5) := by rfl
theorem l7 : claim.left[7]?.bind Encoded.decode = some (.imm .add 13#5 13#5 1#32) := by rfl
theorem l8 : claim.left[8]?.bind Encoded.decode = some (.jump 0xffffffe8#32) := by rfl
theorem l9 : claim.left[9]?.bind Encoded.decode = some (.imm .add 10#5 12#5 0#32) := by rfl
theorem l10 : claim.left[10]?.bind Encoded.decode = some .ret := by rfl
theorem r0 : claim.right[0]?.bind Encoded.decode = some (.imm .add 12#5 0#5 0#32) := by rfl
theorem r1 : claim.right[1]?.bind Encoded.decode = some (.imm .sll 14#5 11#5 2#32) := by rfl
theorem r2 : claim.right[2]?.bind Encoded.decode = some (.reg .add 14#5 10#5 14#5) := by rfl
theorem r3 : claim.right[3]?.bind Encoded.decode = some (.branch .eq 10#5 14#5 20#32) := by rfl
theorem r4 : claim.right[4]?.bind Encoded.decode = some (.load .word 15#5 10#5 0#32) := by rfl
theorem r5 : claim.right[5]?.bind Encoded.decode = some (.reg .add 12#5 12#5 15#5) := by rfl
theorem r6 : claim.right[6]?.bind Encoded.decode = some (.imm .add 10#5 10#5 4#32) := by rfl
theorem r7 : claim.right[7]?.bind Encoded.decode = some (.jump 0xfffffff0#32) := by rfl
theorem r8 : claim.right[8]?.bind Encoded.decode = some (.imm .add 10#5 12#5 0#32) := by rfl
theorem r9 : claim.right[9]?.bind Encoded.decode = some .ret := by rfl

/-- What connects the two loops at their starts when `n` rounds are left: the left has counted to `k`, the right
pointer is `4 * k` bytes further, and both have the same sum. -/
def Holds (s : State) (n : Nat) (l r : State) : Prop :=
  ∃ k : Word, k.toNat + n = (read s.regs 11#5).toNat ∧ l.mem = s.mem ∧ r.mem = s.mem ∧
    read l.regs 13#5 = k ∧ read l.regs 12#5 = read r.regs 12#5 ∧
    read r.regs 10#5 = read s.regs 10#5 + 4#32 * k ∧
    read r.regs 14#5 = read s.regs 10#5 + 4#32 * read s.regs 11#5 ∧
    (∀ x : Reg, x ≠ 12#5 → x ≠ 13#5 → x ≠ 14#5 → x ≠ 15#5 → read l.regs x = read s.regs x) ∧
    (∀ x : Reg, x ≠ 10#5 → x ≠ 12#5 → x ≠ 13#5 → x ≠ 14#5 → x ≠ 15#5 → read r.regs x = read s.regs x)

theorem word_allowed (s : State) (k : Word) (aligned : (read s.regs 10#5).toNat % 4 = 0)
    (small : k.toNat < (read s.regs 11#5).toNat) (limit : (read s.regs 11#5).toNat < 1073741824) :
    allowed (claim.parts s.regs) (read s.regs 10#5 + 4#32 * k + 0#32) 4 false = true := by
  simp only [allowed, claim, Claim.parts, Part.region, Region.Has, List.map, List.any, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_false]
  refine ⟨?_, ?_, rfl⟩ <;> bv_omega

theorem round (s : State) (aligned : (read s.regs 10#5).toNat % 4 = 0)
    (limit : (read s.regs 11#5).toNat < 1073741824) (n : Nat) (l r : State) (h : Holds s (n + 1) l r) :
    ∃ l' r', Reaches claim.left (claim.parts s.regs) 2 l 2 l' ∧
      Reaches claim.right (claim.parts s.regs) 3 r 3 r' ∧ Holds s n l' r' := by
  obtain ⟨k, count, lm, rm, lk, sum, rp, re, lo, ro⟩ := h
  have l11 := lo 11#5 (by decide) (by decide) (by decide) (by decide)
  have l10 := lo 10#5 (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, _,
    .step (step_not_taken l2 ?c1) (.step (step_imm l3) (.step (step_reg l4) (.step (step_load l5 ?a1)
      (.step (step_reg l6) (.step (step_imm l7) (.step (step_jump l8 (by rfl)) .refl)))))),
    .step (step_not_taken r3 ?c2) (.step (step_load r4 ?a2) (.step (step_reg r5) (.step (step_imm r6)
      (.step (step_jump r7 (by rfl)) .refl)))), ?_⟩
  case c1 =>
    simp only [Branch.eval, lk, l11, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq]
    omega
  case c2 =>
    simp only [Branch.eval, rp, re, beq_eq_false_iff_ne]
    intro same; apply absurd same; bv_omega
  case a1 =>
    simp only [Load.size, read_write, Op.eval, lk, l10, shift_two']
    simp only [ne_eq, and_self, and_true, ite_true, ite_false, BitVec.reduceEq, not_false_eq_true, and_false]
    exact word_allowed s k aligned (by omega) limit
  case a2 =>
    simp only [Load.size, rp]
    exact word_allowed s k aligned (by omega) limit
  · refine ⟨k + 1, ?_, lm, rm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · bv_omega
    · simp [read_write, Op.eval, lk]
    · simp [read_write, Op.eval, lk, l10, shift_two, rp, lm, rm, sum, Load.extend]
    · simp [read_write, Op.eval, rp]; bv_omega
    · simp [read_write, re]
    · intro x h12 h13 h14 h15
      simp [read_write, h12, h13, h14, h15, lo x h12 h13 h14 h15]
    · intro x h10 h12 h13 h14 h15
      simp [read_write, h10, h12, h13, h14, h15, ro x h10 h12 h13 h14 h15]

theorem finish (s : State) (l r : State) (h : Holds s 0 l r) :
    ∃ a b, Returns claim.left (claim.parts s.regs) a 2 l ∧ Returns claim.right (claim.parts s.regs) b 3 r ∧
      claim.Agree s.regs a b := by
  obtain ⟨k, count, lm, rm, lk, sum, rp, re, lo, ro⟩ := h
  have l11 := lo 11#5 (by decide) (by decide) (by decide) (by decide)
  have l1 := lo 1#5 (by decide) (by decide) (by decide) (by decide)
  have r1 := ro 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have done : k = read s.regs 11#5 := by bv_omega
  refine ⟨_, _, .step (step_taken l2 ?c1 (by rfl)) (.step (step_imm l9) (.ret (step_ret l10))),
    .step (step_taken r3 ?c2 (by rfl)) (.step (step_imm r8) (.ret (step_ret r9))), ?_⟩
  case c1 => simp [Branch.eval, lk, l11, done, BitVec.ult]
  case c2 => simp [Branch.eval, rp, re, done]
  · refine ⟨?_, ?_, ?_⟩
    · simp [read_write, l1, r1]
    · intro x hx
      simp only [claim, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      obtain ⟨h12, h13, h14, h15⟩ := hx
      by_cases h10 : x = 10#5
      · subst h10; simp [read_write, Op.eval, sum]
      · simp [read_write, h10, lo x h12 h13 h14 h15, ro x h10 h12 h13 h14 h15]
    · intro address _
      simp [lm, rm]

theorem start (s : State) :
    ∃ l r, Reaches claim.left (claim.parts s.regs) 0 s 2 l ∧ Reaches claim.right (claim.parts s.regs) 0 s 3 r ∧
      Holds s (read s.regs 11#5).toNat l r := by
  refine ⟨_, _, .step (step_imm l0) (.step (step_imm l1) .refl),
    .step (step_imm r0) (.step (step_imm r1) (.step (step_reg r2) .refl)), 0#32, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [read_write, Op.eval, read_zero]
  · simp [read_write, Op.eval, read_zero]
  · simp [read_write, Op.eval]
  · simp [read_write, Op.eval, shift_two]
  · intro x h12 h13 h14 h15
    simp [read_write, h12, h13, h14, h15]
  · intro x h10 h12 h13 h14 h15
    simp [read_write, h10, h12, h13, h14, h15]
"
  proof := "  refine ⟨⟨⟨fun _ => 0#32, fun _ => 0#8⟩, ?_⟩, ?_⟩
  · simp [Claim.Allows, claim, Cond.Holds, RV32.read]
  · intro s allows
    have aligned : (read s.regs 10#5).toNat % 4 = 0 := allows.1 (.multipleOf 10#5 4) (by simp [claim])
    have limit : (read s.regs 11#5).toNat < 1073741824 := allows.1 (.below 11#5 0x40000000#32) (by simp [claim])
    obtain ⟨l, r, toLeft, toRight, holds⟩ := start s
    obtain ⟨a, b, ha, hb, agree⟩ :=
      Returns.together (Holds s) (claim.Agree s.regs) (round s aligned limit) (finish s) _ l r holds
    exact ⟨a, b, Returns.of_reaches toLeft ha, Returns.of_reaches toRight hb, agree⟩"

/--
The proof for `forwardBackward`. The loops have no equal sums on the way, so each is connected with the sum of a
range of words, `wordsSum`: the forward loop has added up the words before number `k`, and the backward loop those
from number `a1` on. Both end with the sum of all words.
-/
def forwardBackwardProof : Draft where
  verdict := .equivalent
  imports := ["Matchmark.Prove.Loops"]
  lemmas := "open Matchmark.Prove

theorem l0 : claim.left[0]?.bind Encoded.decode = some (.imm .add 12#5 0#5 0#32) := by rfl
theorem l1 : claim.left[1]?.bind Encoded.decode = some (.imm .add 13#5 0#5 0#32) := by rfl
theorem l2 : claim.left[2]?.bind Encoded.decode = some (.branch .geu 13#5 11#5 28#32) := by rfl
theorem l3 : claim.left[3]?.bind Encoded.decode = some (.imm .sll 14#5 13#5 2#32) := by rfl
theorem l4 : claim.left[4]?.bind Encoded.decode = some (.reg .add 14#5 10#5 14#5) := by rfl
theorem l5 : claim.left[5]?.bind Encoded.decode = some (.load .word 15#5 14#5 0#32) := by rfl
theorem l6 : claim.left[6]?.bind Encoded.decode = some (.reg .add 12#5 12#5 15#5) := by rfl
theorem l7 : claim.left[7]?.bind Encoded.decode = some (.imm .add 13#5 13#5 1#32) := by rfl
theorem l8 : claim.left[8]?.bind Encoded.decode = some (.jump 0xffffffe8#32) := by rfl
theorem l9 : claim.left[9]?.bind Encoded.decode = some (.imm .add 10#5 12#5 0#32) := by rfl
theorem l10 : claim.left[10]?.bind Encoded.decode = some .ret := by rfl
theorem r0 : claim.right[0]?.bind Encoded.decode = some (.imm .add 12#5 0#5 0#32) := by rfl
theorem r1 : claim.right[1]?.bind Encoded.decode = some (.branch .eq 11#5 0#5 28#32) := by rfl
theorem r2 : claim.right[2]?.bind Encoded.decode = some (.imm .add 11#5 11#5 0xffffffff#32) := by rfl
theorem r3 : claim.right[3]?.bind Encoded.decode = some (.imm .sll 14#5 11#5 2#32) := by rfl
theorem r4 : claim.right[4]?.bind Encoded.decode = some (.reg .add 14#5 10#5 14#5) := by rfl
theorem r5 : claim.right[5]?.bind Encoded.decode = some (.load .word 15#5 14#5 0#32) := by rfl
theorem r6 : claim.right[6]?.bind Encoded.decode = some (.reg .add 12#5 12#5 15#5) := by rfl
theorem r7 : claim.right[7]?.bind Encoded.decode = some (.jump 0xffffffe8#32) := by rfl
theorem r8 : claim.right[8]?.bind Encoded.decode = some (.imm .add 10#5 12#5 0#32) := by rfl
theorem r9 : claim.right[9]?.bind Encoded.decode = some .ret := by rfl

/-- The sum of the buffer: the words from `a0` on, as many as `a1` says. -/
def total (s : State) : Word := wordsSum s.mem (read s.regs 10#5) (read s.regs 11#5).toNat

/-- The left loop at its start with `n` rounds left: it has added up the first `k` words. -/
def Forward (s : State) (n : Nat) (l : State) : Prop :=
  ∃ k : Word, k.toNat + n = (read s.regs 11#5).toNat ∧ l.mem = s.mem ∧ read l.regs 13#5 = k ∧
    read l.regs 12#5 = wordsSum s.mem (read s.regs 10#5) k.toNat ∧
    (∀ x : Reg, x ≠ 12#5 → x ≠ 13#5 → x ≠ 14#5 → x ≠ 15#5 → read l.regs x = read s.regs x)

/-- The right loop at its start with `n` rounds left: it has added up the words from number `n` to the end. -/
def Backward (s : State) (n : Nat) (r : State) : Prop :=
  (read r.regs 11#5).toNat = n ∧ n ≤ (read s.regs 11#5).toNat ∧ r.mem = s.mem ∧
    read r.regs 12#5 = total s - wordsSum s.mem (read s.regs 10#5) n ∧
    (∀ x : Reg, x ≠ 11#5 → x ≠ 12#5 → x ≠ 13#5 → x ≠ 14#5 → x ≠ 15#5 → read r.regs x = read s.regs x)

/-- How both end: with the sum in `a0`, memory as it was, and the registers that count as they were. -/
def Ends (s : State) (e : Exit) : Prop :=
  e.target = read s.regs 1#5 &&& 0xfffffffe#32 ∧ e.mem = s.mem ∧ read e.regs 10#5 = total s ∧
    ∀ x : Reg, x ≠ 10#5 → x ≠ 11#5 → x ≠ 12#5 → x ≠ 13#5 → x ≠ 14#5 → x ≠ 15#5 → read e.regs x = read s.regs x

theorem word_allowed (s : State) (k : Word) (aligned : (read s.regs 10#5).toNat % 4 = 0)
    (small : k.toNat < (read s.regs 11#5).toNat) (limit : (read s.regs 11#5).toNat < 1073741824) :
    allowed (claim.parts s.regs) (read s.regs 10#5 + 4#32 * k + 0#32) 4 false = true := by
  simp only [allowed, claim, Claim.parts, Part.region, Region.Has, List.map, List.any, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_false]
  refine ⟨?_, ?_, rfl⟩ <;> bv_omega

theorem forward (s : State) (aligned : (read s.regs 10#5).toNat % 4 = 0)
    (limit : (read s.regs 11#5).toNat < 1073741824) :
    ∀ n l, Forward s n l → ∃ a, Returns claim.left (claim.parts s.regs) a 2 l ∧ Ends s a := by
  apply Returns.of_rounds
  · intro n l ⟨k, count, lm, lk, sum, lo⟩
    have l11 := lo 11#5 (by decide) (by decide) (by decide) (by decide)
    have l10 := lo 10#5 (by decide) (by decide) (by decide) (by decide)
    refine ⟨_, .step (step_not_taken l2 ?c) (.step (step_imm l3) (.step (step_reg l4) (.step (step_load l5 ?a)
      (.step (step_reg l6) (.step (step_imm l7) (.step (step_jump l8 (by rfl)) .refl)))))), k + 1, ?_, lm, ?_, ?_, ?_⟩
    case c =>
      simp only [Branch.eval, lk, l11, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq]
      omega
    case a =>
      simp only [Load.size, read_write, Op.eval, lk, l10, shift_two']
      simp only [ne_eq, and_self, and_true, ite_true, ite_false, BitVec.reduceEq, not_false_eq_true]
      exact word_allowed s k aligned (by omega) limit
    · bv_omega
    · simp [read_write, Op.eval, lk]
    · have next : (k + 1).toNat = k.toNat + 1 := by bv_omega
      have same : BitVec.ofNat 32 k.toNat = k := by bv_omega
      simp only [read_write, Op.eval, lk, l10, shift_two', lm, sum, Load.extend, Load.size]
      simp only [ne_eq, and_self, and_true, ite_true, ite_false, BitVec.reduceEq, not_false_eq_true]
      rw [next, wordsSum_succ, same]
      simp
    · intro x h12 h13 h14 h15
      simp [read_write, h12, h13, h14, h15, lo x h12 h13 h14 h15]
  · intro l ⟨k, count, lm, lk, sum, lo⟩
    have l11 := lo 11#5 (by decide) (by decide) (by decide) (by decide)
    have l1 := lo 1#5 (by decide) (by decide) (by decide) (by decide)
    have done : k = read s.regs 11#5 := by bv_omega
    refine ⟨_, .step (step_taken l2 ?c (by rfl)) (.step (step_imm l9) (.ret (step_ret l10))), ?_, lm, ?_, ?_⟩
    case c => simp [Branch.eval, lk, l11, done, BitVec.ult]
    · simp [read_write, l1]
    · simp [read_write, Op.eval, sum, done, total]
    · intro x h10 h11 h12 h13 h14 h15
      simp [read_write, h10, lo x h12 h13 h14 h15]

theorem backward (s : State) (aligned : (read s.regs 10#5).toNat % 4 = 0)
    (limit : (read s.regs 11#5).toNat < 1073741824) :
    ∀ n r, Backward s n r → ∃ b, Returns claim.right (claim.parts s.regs) b 1 r ∧ Ends s b := by
  apply Returns.of_rounds
  · intro n r ⟨count, small, rm, sum, ro⟩
    have r10 := ro 10#5 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨_, .step (step_not_taken r1 ?c) (.step (step_imm r2) (.step (step_imm r3) (.step (step_reg r4)
      (.step (step_load r5 ?a) (.step (step_reg r6) (.step (step_jump r7 (by rfl)) .refl)))))), ?_, ?_, rm, ?_, ?_⟩
    case c =>
      simp only [Branch.eval, read_zero, beq_eq_false_iff_ne]
      intro zero; rw [zero] at count; simp at count
    case a =>
      simp only [Load.size, read_write, Op.eval, r10, shift_two']
      simp only [ne_eq, and_self, and_true, ite_true, ite_false, BitVec.reduceEq, not_false_eq_true]
      exact word_allowed s _ aligned (by bv_omega) limit
    · have down : (read r.regs 11#5 + 0xffffffff#32).toNat = n := by bv_omega
      simp only [read_write, Op.eval]
      simp only [ne_eq, and_self, and_true, ite_true, ite_false, BitVec.reduceEq, not_false_eq_true]
      exact down
    · omega
    · have same : BitVec.ofNat 32 n = read r.regs 11#5 + 0xffffffff#32 := by bv_omega
      simp only [read_write, Op.eval, r10, shift_two', rm, sum, Load.extend, Load.size]
      simp only [ne_eq, and_self, and_true, ite_true, ite_false, BitVec.reduceEq, not_false_eq_true]
      rw [wordsSum_succ, same, BitVec.add_zero]
      generalize total s = t
      generalize wordsSum s.mem (read s.regs 10#5) n = a
      generalize readMem s.mem _ 4 = b
      bv_omega
    · intro x h11 h12 h13 h14 h15
      simp [read_write, h11, h12, h13, h14, h15, ro x h11 h12 h13 h14 h15]
  · intro r ⟨count, small, rm, sum, ro⟩
    have r1' := ro 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have zero : read r.regs 11#5 = 0#32 := by bv_omega
    refine ⟨_, .step (step_taken r1 ?c (by rfl)) (.step (step_imm r8) (.ret (step_ret r9))), ?_, rm, ?_, ?_⟩
    case c => simp [Branch.eval, zero, read_zero]
    · simp [read_write, r1']
    · simp [read_write, Op.eval, sum, wordsSum_zero]
    · intro x h10 h11 h12 h13 h14 h15
      simp [read_write, h10, ro x h11 h12 h13 h14 h15]

theorem start (s : State) :
    (∃ l, Reaches claim.left (claim.parts s.regs) 0 s 2 l ∧ Forward s (read s.regs 11#5).toNat l) ∧
    ∃ r, Reaches claim.right (claim.parts s.regs) 0 s 1 r ∧ Backward s (read s.regs 11#5).toNat r := by
  refine ⟨⟨_, .step (step_imm l0) (.step (step_imm l1) .refl), 0#32, ?_, rfl, ?_, ?_, ?_⟩,
    ⟨_, .step (step_imm r0) .refl, ?_, Nat.le_refl _, rfl, ?_, ?_⟩⟩
  · simp
  · simp [read_write, Op.eval, read_zero]
  · simp [read_write, Op.eval, read_zero, wordsSum_zero]
  · intro x h12 h13 h14 h15
    simp [read_write, h12, h13]
  · simp [read_write]
  · simp [read_write, Op.eval, read_zero, total]
  · intro x h11 h12 h13 h14 h15
    simp [read_write, h12]
"
  proof := "  refine ⟨⟨⟨fun _ => 0#32, fun _ => 0#8⟩, ?_⟩, ?_⟩
  · simp [Claim.Allows, claim, Cond.Holds, RV32.read]
  · intro s allows
    have aligned : (read s.regs 10#5).toNat % 4 = 0 := allows.1 (.multipleOf 10#5 4) (by simp [claim])
    have limit : (read s.regs 11#5).toNat < 1073741824 := allows.1 (.below 11#5 0x40000000#32) (by simp [claim])
    obtain ⟨⟨l, toLeft, holdsLeft⟩, ⟨r, toRight, holdsRight⟩⟩ := start s
    obtain ⟨a, onLeft, ha⟩ := forward s aligned limit _ l holdsLeft
    obtain ⟨b, onRight, hb⟩ := backward s aligned limit _ r holdsRight
    refine ⟨a, b, Returns.of_reaches toLeft onLeft, Returns.of_reaches toRight onRight, ?_, ?_, ?_⟩
    · rw [ha.1, hb.1]
    · intro x hx
      simp only [claim, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      obtain ⟨h11, h12, h13, h14, h15⟩ := hx
      by_cases h10 : x = 10#5
      · subst h10; rw [ha.2.2.1, hb.2.2.1]
      · rw [ha.2.2.2 x h10 h11 h12 h13 h14 h15, hb.2.2.2 x h10 h11 h12 h13 h14 h15]
    · intro address _
      rw [ha.2.1, hb.2.1]"

/-- `inStep` with `sub a2, a2, a5` in the right loop. -/
def subtracts : Claim := { inStep with right := pointer.set 5 (.word 0x40f60633#32) }

/-- `forwardBackward` with `lw a5, 4(a4)` in the backward loop, which reads one word too far. -/
def readsTooFar : Claim := { forwardBackward with right := backward.set 5 (.word 0x00472783#32) }

def suite : Suite where
  name := "loops"
  run _ := IO.FS.withTempDir fun dir => do
    let other := "rejected: it does not prove this claim: "
    let accepted := "accepted: [Lean default, "
    let one (name : String) (good changed : Claim) (proof : Draft) : IO Result := do
      let file ← proofOf do (← Workshop.setUp (dir / name) good).try proof 300
      let started ← IO.monoMsNow
      let answer := Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge good .equivalent file)
      let seconds := ((← IO.monoMsNow) - started) / 1000
      let refused := Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge changed .equivalent file)
      let again ← (← Workshop.setUp (dir / s!"{name}-changed") changed).try proof 300
      return .all [
        check s!"{name}: {answer} after {seconds} seconds" (answer.startsWith accepted),
        check s!"{name} for changed code: {refused}" (refused.startsWith other),
        check s!"{name}: the same proof text is accepted for changed code"
          (match again with | .ok _ => false | .error _ => true)]
    sideBySide [
      one "in-step" inStep subtracts inStepProof,
      one "forward-backward" forwardBackward readsTooFar forwardBackwardProof]

end Tests.Loops
