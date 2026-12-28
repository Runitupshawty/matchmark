/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Memory
import Matchmark.Prove.Sat.Index

/-!
# Showing that code returns

The model says what one step is, and that code returns if steps lead to a `ret`. For one input, `runFor`
takes these steps.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32
open Sat (Index ready)

/--
The most steps that code with branches or jumps gets for one input, in the search and when a proved
difference is shown. A proof about two loops of 4,000 steps that load and store takes each checker 4 to 8
seconds and up to 1.2 GB on GitHub's machines, and the whole comparison takes 45 seconds.
-/
def searchStepLimit : Nat := 4096

/-- The register that an instruction writes, if it writes one. -/
private def written : Instr → Option Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd _ | .load _ rd .. => some rd
  | .branch .. | .jump .. | .store .. | .ret => none

/-- `count` numbers of `width` bits as one number. The one at `first` has the lowest bits. -/
private def joined {width : Nat} (part : Nat → BitVec width) : Nat → Nat → Nat
  | 0, _ => 0
  | count + 1, first => (part first).toNat + 2 ^ width * joined part count (first + 1)

/-- Where the 32 bits of a register begin in the number that holds all registers. The 64 bits below them are free. -/
private def place (x : Reg) : Nat :=
  64 + 32 * x.toNat

/-- All registers in one number. -/
private def inOne (regs : Regs) : Nat :=
  2 ^ 64 * joined (fun i => regs (.ofNat 5 i)) 32 0

/-- The word of memory with this number: the four bytes from address `4 * number` on. -/
private def wordAt (start : State) (words : Index (Nat × Nat)) (number : Nat) : Nat :=
  match words.find number with
  | some word => word
  | none => joined (fun address => start.mem (.ofNat 32 address)) 4 (4 * number)

/--
The state with these registers, all in one number, in which these words of memory are different from the start.
Lean's kernel calculates with such a large number quickly, and finds something in such a table quickly, however
many steps were before.
-/
private def now (start : State) (registers : Nat) (words : Index (Nat × Nat)) : State where
  regs x := .ofNat 32 (registers >>> place x)
  mem address := .ofNat 8 (wordAt start words (address.toNat / 4) >>> (8 * (address.toNat % 4)))

/-- `all` with the lowest bits of `value` in the `width` bits from bit `place` on. -/
private def replace (all place width value : Nat) : Nat :=
  all ^^^ ((((all >>> place) ^^^ value) % 2 ^ width) <<< place)

/--
The same registers with the number of steps left in the 64 bits below them. lean4lean, one of the judge's
checkers, looks up what it has calculated by the lowest 64 bits of a number. If they were the same at every
step, it would go through all earlier steps each time.
-/
private def counted (registers n : Nat) : Nat :=
  registers ^^^ ((registers ^^^ n) % 2 ^ 64)

/--
`go` with the registers and words after this instruction, which has led to the state `s`. A load and a store
work on a whole word, which takes the kernel less time than their single bytes in `s`.
-/
private def after {α : Type} (i : Instr) (start s : State) (registers : Nat) (words : Index (Nat × Nat))
    (go : Nat → Index (Nat × Nat) → α) : α :=
  match i with
  | .load op rd base offset =>
    ready (read (now start registers words).regs base + offset).toNat fun address =>
      ready (address / 4) fun number => ready (wordAt start words number) fun word =>
        let value := op.extend (.ofNat 32 ((word >>> (8 * (address % 4))) % 2 ^ (8 * op.size)))
        ready (replace registers (place rd) 32 value.toNat) fun registers => go registers words
  | .store op base source offset =>
    ready (read (now start registers words).regs base + offset).toNat fun address =>
      ready (address / 4) fun number =>
        let value := (read (now start registers words).regs source).toNat
        ready (replace (wordAt start words number) (8 * (address % 4)) (8 * op.size) value) fun word =>
          (words.put word number).ready fun words => go registers words
  | i =>
    match written i with
    | some rd =>
      ready (replace registers (place rd) 32 (s.regs rd).toNat) fun registers => go registers words
    | none => go registers words

private def runFrom (code : List Encoded) (parts : List Region) (start : State) :
    Nat → Nat → Nat → Index (Nat × Nat) → Option Exit
  | 0, _, _, _ => none
  | n + 1, index, registers, words =>
    match step code parts index (now start registers words), code[index]?.bind Encoded.decode with
    | some (.exit e), _ => some e
    | some (.at next s), some i =>
      ready next fun next => after i start s registers words fun registers words =>
        ready (counted registers n) fun registers => runFrom code parts start n next registers words
    | _, _ => none

/--
Takes at most `n` steps, with these parts of memory. `none` means that the code did not return within them, or
that it got to something that the model does not cover, such as a load from another address.
-/
def runFor (code : List Encoded) (parts : List Region) (n index : Nat) (s : State) : Option Exit :=
  ready (inOne s.regs) fun registers => runFrom code parts s n index registers .empty

private theorem joined_at {width : Nat} (part : Nat → BitVec width) {count i : Nat} (first : Nat) (hi : i < count) :
    .ofNat width (joined part count first >>> (width * i)) = part (first + i) := by
  induction count generalizing first i with
  | zero => cases hi
  | succ count ih =>
    cases i with
    | zero =>
      refine BitVec.eq_of_toNat_eq ((Nat.add_mul_mod_self_left ..).trans ?_)
      exact Nat.mod_eq_of_lt (part first).isLt
    | succ i =>
      have next : joined part (count + 1) first >>> (width * (i + 1)) =
          joined part count (first + 1) >>> (width * i) := by
        rw [Nat.mul_succ, Nat.add_comm (width * i), Nat.shiftRight_add]
        refine congrArg (· >>> (width * i)) ((Nat.shiftRight_eq_div_pow ..).trans ?_)
        refine (Nat.add_mul_div_left _ _ (Nat.two_pow_pos width)).trans ?_
        rw [Nat.div_eq_of_lt (part first).isLt, Nat.zero_add]
      rw [next, ih (first + 1) (Nat.lt_of_succ_lt_succ hi), Nat.add_right_comm, Nat.add_assoc]

private theorem now_start (s : State) : now s (inOne s.regs) .empty = s := by
  have nothing (number : Nat) : (.empty : Index (Nat × Nat)).find number = none := by
    simpa [Index.ofList, Index.empty] using Index.find_ofList 8 [] number
  refine congr (congrArg State.mk (funext fun reg => ?_)) (funext fun address => ?_)
  · rw [place, Nat.shiftRight_add, inOne, Nat.shiftRight_eq_div_pow _ 64, Nat.mul_div_cancel_left _ (by decide)]
    refine (joined_at _ 0 reg.isLt).trans ?_
    rw [Nat.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [wordAt, nothing]
    refine (joined_at _ _ (Nat.mod_lt _ (by decide))).trans ?_
    rw [Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem replace_inside (all value : Nat) {place width k i : Nat} (h : i + k ≤ width) :
    BitVec.ofNat k (replace all place width value >>> (place + i)) = .ofNat k (value >>> i) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have small : i + j < width := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj i) h
  simp [replace, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.add_assoc, small]

private theorem replace_outside (all value : Nat) {place width k i : Nat} (h : i + k ≤ place ∨ place + width ≤ i) :
    BitVec.ofNat k (replace all place width value >>> i) = .ofNat k (all >>> i) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have other : ¬ (place ≤ i + j ∧ i + j - place < width) := by
    rintro ⟨low, high⟩
    cases h with
    | inl h => exact Nat.not_le.2 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj i) h) low
    | inr h =>
      exact Nat.not_le.2 ((Nat.sub_lt_iff_lt_add' low).1 high) (Nat.le_trans h (Nat.le_add_right i j))
  have none : (decide (i + j ≥ place) && decide (i + j - place < width)) = false := by
    simpa using other
  simp only [replace, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, ← Bool.and_assoc, none, Bool.false_and, Bool.xor_false]

private theorem now_counted (start : State) (registers n : Nat) (words : Index (Nat × Nat)) :
    now start (counted registers n) words = now start registers words :=
  congrArg (State.mk · _) (funext fun _ =>
    replace_outside (place := 0) (width := 64) registers n (.inr (Nat.le_add_right 64 _)))

private theorem now_write (start : State) (registers : Nat) (words : Index (Nat × Nat)) (rd : Reg) (value : Word) :
    now start (replace registers (place rd) 32 value.toNat) words =
      ⟨write (now start registers words).regs rd value, (now start registers words).mem⟩ := by
  refine congrArg (State.mk · _) (funext fun reg => ?_)
  unfold write
  by_cases e : reg = rd
  · subst e
    rw [ite_eq_left rfl]
    refine (replace_inside registers value.toNat (i := 0) (Nat.le_refl 32)).trans ?_
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [ite_eq_right e]
    refine replace_outside registers value.toNat ?_
    exact (Nat.lt_or_gt_of_ne fun same => e (BitVec.eq_of_toNat_eq same)).imp
      (fun lt => Nat.add_le_add_left (Nat.mul_le_mul_left 32 lt) 64)
      (fun lt => Nat.add_le_add_left (Nat.mul_le_mul_left 32 lt) 64)

/-- What a step makes of the state `before`. -/
private theorem state_of_step {code : List Encoded} {parts : List Region} {index next : Nat} {before s : State}
    {i : Instr} (h : step code parts index before = some (.at next s))
    (hi : code[index]?.bind Encoded.decode = some i) :
    match i with
    | .load op rd base offset => (read before.regs base + offset).toNat % op.size = 0 ∧
      s = ⟨write before.regs rd (op.extend (readMem before.mem (read before.regs base + offset) op.size)), before.mem⟩
    | .store op base source offset => (read before.regs base + offset).toNat % op.size = 0 ∧
      s = ⟨before.regs, writeMem before.mem (read before.regs base + offset) (read before.regs source) op.size⟩
    | i =>
      match written i with
      | some rd => ∃ value, s = ⟨write before.regs rd value, before.mem⟩
      | none => s = before := by
  have aligned {a : Word} {n : Nat} {store : Bool} (ok : allowed parts a n store = true) : a.toNat % n = 0 :=
    of_decide_eq_true (Bool.and_eq_true_iff.1 ok).1
  unfold step at h
  simp only [hi] at h
  cases i with
  | branch c a b offset =>
    simp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; rfl
    · cases h; rfl
  | jump offset =>
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h; rfl
  | load op rd rs1 offset =>
    simp only at h
    split at h
    · rename_i ok; cases h; exact ⟨aligned ok, rfl⟩
    · cases h
  | store op rs1 rs2 offset =>
    simp only at h
    split at h
    · rename_i ok; cases h; exact ⟨aligned ok, rfl⟩
    · cases h
  | ret => cases h
  | reg op rd rs1 rs2 => cases h; exact ⟨_, rfl⟩
  | imm op rd rs1 value => cases h; exact ⟨_, rfl⟩
  | lui rd value => cases h; exact ⟨_, rfl⟩

/-- The bytes from an address on that is a multiple of their number are all in one word. -/
private theorem in_word {a : Word} {size k : Nat} (four : size ∣ 4) (h : a.toNat % size = 0) (hk : k < size) :
    (a + .ofNat 32 k).toNat / 4 = a.toNat / 4 ∧ (a + .ofNat 32 k).toNat % 4 = a.toNat % 4 + k := by
  have near : a.toNat % 4 + k < 4 := by
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero ((Nat.mod_mod_of_dvd _ four).trans h)
    obtain ⟨r, hr⟩ := four
    have less : a.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [hm] at less ⊢
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hr ▸ Nat.mul_le_mul_left size
      (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_eq less hr)))
  have sum : a.toNat + k = 4 * (a.toNat / 4) + (a.toNat % 4 + k) := by
    rw [← Nat.add_assoc, Nat.div_add_mod]
  have small : a.toNat + k < 2 ^ 32 := by
    rw [sum]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left near _) (Nat.mul_le_mul_left 4
      ((Nat.div_lt_iff_lt_mul (by decide)).2 a.isLt : a.toNat / 4 < 2 ^ 30))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt small, sum,
    Nat.mul_add_div (by decide), Nat.mul_add_mod, Nat.div_eq_of_lt near, Nat.mod_eq_of_lt near]
  exact ⟨rfl, rfl⟩

/-- Each byte that a store writes. -/
private theorem write_at (m : Mem) (a v : Word) {n k : Nat} (hn : n ≤ 4) (hk : k < n) :
    writeMem m a v n (a + .ofNat 32 k) = .ofNat 8 (v.toNat >>> (8 * k)) := by
  induction n generalizing a v k with
  | zero => cases hk
  | succ n ih =>
    cases k with
    | zero =>
      rw [BitVec.add_zero]
      exact (ite_eq_left rfl).trans (BitVec.ofNat_toNat ..).symm
    | succ k =>
      have ne : a + .ofNat 32 (k + 1) ≠ a := fun e => by
        have zero := congrArg BitVec.toNat (BitVec.add_right_eq_self.1 e)
        rw [toNat_ofNat_near (Nat.lt_of_lt_of_le hk hn)] at zero
        cases zero
      refine (ite_eq_right ne).trans ?_
      rw [add_next a k, ih _ _ (Nat.le_of_succ_le hn) (Nat.lt_of_succ_lt_succ hk), BitVec.toNat_ushiftRight,
        ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]

/-- What a load reads, if all its bytes are in this number. -/
private theorem read_word {m : Mem} {a : Word} {n number : Nat}
    (h : ∀ k < n, m (a + .ofNat 32 k) = .ofNat 8 (number >>> (8 * k))) :
    readMem m a n = .ofNat 32 (number % 2 ^ (8 * n)) := by
  induction n generalizing a number with
  | zero => rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    have first : m a = .ofNat 8 number := by simpa using h 0 (Nat.succ_pos n)
    have rest : readMem m (a + 1#32) n = .ofNat 32 ((number >>> 8) % 2 ^ (8 * n)) := ih fun k hk => by
      rw [← add_next, h (k + 1) (Nat.succ_lt_succ hk), Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
    rw [readMem, rest, first]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mul_succ]
    by_cases low : i < 8
    · simp [low, hi, Nat.lt_of_lt_of_le low (Nat.le_add_left 8 _)]
    · have high := Nat.le_of_not_lt low
      simp [low, hi, Nat.add_sub_cancel' high, Nat.sub_lt_iff_lt_add high, Nat.lt_trans hi (by decide : 32 < 40)]

private theorem now_load (start : State) (registers : Nat) (words : Index (Nat × Nat)) {a : Word} {size : Nat}
    (four : size ∣ 4) (aligned : a.toNat % size = 0) :
    readMem (now start registers words).mem a size =
      .ofNat 32 ((wordAt start words (a.toNat / 4) >>> (8 * (a.toNat % 4))) % 2 ^ (8 * size)) :=
  read_word fun k hk => by
    obtain ⟨word, place⟩ := in_word four aligned hk
    show BitVec.ofNat 8 (wordAt start words (BitVec.toNat _ / 4) >>> (8 * (BitVec.toNat _ % 4))) = _
    rw [word, place, Nat.mul_add, Nat.shiftRight_add]

private theorem now_store (start : State) (registers : Nat) (words : Index (Nat × Nat)) {a : Word} {size : Nat}
    (value : Word) (four : size ∣ 4) (aligned : a.toNat % size = 0) :
    now start registers (words.put (replace (wordAt start words (a.toNat / 4)) (8 * (a.toNat % 4)) (8 * size)
      value.toNat) (a.toNat / 4)) =
      ⟨(now start registers words).regs, writeMem (now start registers words).mem a value size⟩ := by
  refine congrArg (State.mk _) (funext fun address => ?_)
  by_cases mine : ∃ k < size, address = a + .ofNat 32 k
  · obtain ⟨k, hk, rfl⟩ := mine
    obtain ⟨word, place⟩ := in_word four aligned hk
    rw [write_at _ _ _ (Nat.le_of_dvd (by decide) four) hk]
    rw [word, place, wordAt, Index.find_put, ite_eq_left rfl, Nat.mul_add]
    exact replace_inside _ _ (Nat.mul_le_mul_left 8 hk)
  · rw [write_other _ _ _ _ _ fun k hk same => mine ⟨k, hk, same⟩]
    show _ = BitVec.ofNat 8 _
    by_cases same : address.toNat / 4 = a.toNat / 4
    · rw [same, wordAt, Index.find_put, ite_eq_left rfl]
      refine replace_outside _ _ (Decidable.byContradiction fun between => mine ?_)
      obtain ⟨after, before⟩ := not_or.1 between
      have after : a.toNat % 4 ≤ address.toNat % 4 :=
        Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_not_le after))
      have before : address.toNat % 4 < a.toNat % 4 + size :=
        Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.mul_add .. ▸ Nat.lt_of_not_le before)
      refine ⟨address.toNat % 4 - a.toNat % 4, Nat.sub_lt_left_of_lt_add after before, BitVec.eq_of_toNat_eq ?_⟩
      have sum : a.toNat + (address.toNat % 4 - a.toNat % 4) = address.toNat := by
        rw [← Nat.div_add_mod a.toNat 4, Nat.mul_add_mod, Nat.mod_mod, Nat.add_assoc, Nat.add_sub_cancel' after,
          ← same, Nat.div_add_mod]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, sum, Nat.mod_eq_of_lt address.isLt]
    · rw [wordAt, Index.find_put, ite_eq_right same]; rfl

private theorem after_eq {α : Type} {code : List Encoded} {parts : List Region} {index next registers : Nat}
    {start s : State} {i : Instr} {words : Index (Nat × Nat)}
    (h : step code parts index (now start registers words) = some (.at next s))
    (hi : code[index]?.bind Encoded.decode = some i) (go : Nat → Index (Nat × Nat) → α) :
    ∃ registers' words', after i start s registers words go = go registers' words' ∧
      now start registers' words' = s := by
  have state := state_of_step h hi
  have value (rd : Reg) (value : Word)
      (e : s = ⟨write (now start registers words).regs rd value, (now start registers words).mem⟩) :
      now start (replace registers (place rd) 32 (s.regs rd).toNat) words = s := by
    have here : s.regs rd = value := by rw [e]; exact ite_eq_left rfl
    rw [here, now_write, e]
  cases i with
  | load op rd base offset =>
    simp only [after, Sat.ready_eq]
    refine ⟨_, _, rfl, (now_write ..).trans ?_⟩
    rw [state.2, now_load _ _ _ (by cases op <;> decide) state.1]
  | store op base source offset =>
    simp only [after, Sat.ready_eq, Index.ready_eq]
    exact ⟨_, _, rfl, (now_store _ _ _ _ (by cases op <;> decide) state.1).trans state.2.symm⟩
  | reg | imm | lui =>
    simp only [after, written, Sat.ready_eq]
    exact ⟨_, _, rfl, value _ _ state.choose_spec⟩
  | branch | jump | ret => exact ⟨_, _, rfl, state.symm⟩

private theorem returns_of_runFrom {code : List Encoded} {parts : List Region} {start : State} {e : Exit}
    {n index registers : Nat} {words : Index (Nat × Nat)}
    (h : runFrom code parts start n index registers words = some e) :
    Returns code parts e index (now start registers words) := by
  induction n generalizing index registers words with
  | zero => cases h
  | succ n ih =>
    unfold runFrom at h
    split at h
    · rename_i hs
      cases h
      exact .ret hs
    · rename_i hs hi
      rw [Sat.ready_eq] at h
      obtain ⟨registers', words', eq, state⟩ := after_eq hs hi fun registers words =>
        ready (counted registers n) fun registers => runFrom code parts start n _ registers words
      rw [eq, Sat.ready_eq] at h
      exact .step hs (state ▸ now_counted start registers' n words' ▸ ih h)
    · cases h

/-- Such a run is one of the model. -/
theorem returns_of_runFor {code : List Encoded} {parts : List Region} {e : Exit} {n index : Nat} {s : State}
    (h : runFor code parts n index s = some e) : Returns code parts e index s :=
  now_start s ▸ returns_of_runFrom ((Sat.ready_eq ..).symm.trans h)

/-- The addresses that this instruction stores to, if it leads to the state `s`. -/
private def storedAt (s : State) : Instr → List Word
  | .store op base _ offset => (List.range op.size).map fun k => read s.regs base + offset + .ofNat 32 k
  | _ => []

private def storedFrom (code : List Encoded) (parts : List Region) (start : State) :
    Nat → Nat → Nat → Index (Nat × Nat) → List Word
  | 0, _, _, _ => []
  | n + 1, index, registers, words =>
    match step code parts index (now start registers words), code[index]?.bind Encoded.decode with
    | some (.at next s), some i =>
      storedAt s i ++ after i start s registers words fun registers words =>
        storedFrom code parts start n next (counted registers n) words
    | _, _ => []

/-- The addresses of all bytes that such a run stores to, once for each time. -/
def storedBy (code : List Encoded) (parts : List Region) (n index : Nat) (s : State) : List Word :=
  storedFrom code parts s n index (inOne s.regs) .empty

private theorem after_go {α : Type} (i : Instr) (start s : State) (registers : Nat) (words : Index (Nat × Nat))
    (go : Nat → Index (Nat × Nat) → α) :
    after i start s registers words go =
      go (after i start s registers words Prod.mk).1 (after i start s registers words Prod.mk).2 := by
  unfold after
  split
  · simp only [Sat.ready_eq]
  · simp only [Sat.ready_eq, Index.ready_eq]
  · split <;> simp only [Sat.ready_eq]

private theorem mem_of_exit {code : List Encoded} {parts : List Region} {index : Nat} {before : State} {e : Exit}
    (h : step code parts index before = some (.exit e)) : e.mem = before.mem := by
  unfold step at h
  simp only at h
  split at h
  case h_6 => cases h; rfl
  all_goals (repeat' split at h) <;> simp at h

/-- Only a store changes memory, and only the bytes that it stores to. -/
private theorem mem_of_step {code : List Encoded} {parts : List Region} {index next : Nat} {before s : State}
    {i : Instr} (h : step code parts index before = some (.at next s))
    (hi : code[index]?.bind Encoded.decode = some i) {address : Word} (other : address ∉ storedAt s i) :
    s.mem address = before.mem address := by
  have state := state_of_step h hi
  cases i with
  | load => rw [state.2]
  | store op base source offset =>
    cases state.2
    exact write_other _ _ _ _ _ fun k hk e => other (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, e.symm⟩)
  | reg | imm | lui => rw [state.choose_spec]
  | branch | jump | ret => exact congrArg (State.mem · address) state

private theorem mem_of_storedFrom {code : List Encoded} {parts : List Region} {start : State} {e : Exit}
    {n index registers : Nat} {words : Index (Nat × Nat)}
    (h : runFrom code parts start n index registers words = some e) {address : Word}
    (other : address ∉ storedFrom code parts start n index registers words) :
    e.mem address = (now start registers words).mem address := by
  induction n generalizing index registers words with
  | zero => cases h
  | succ n ih =>
    unfold runFrom at h
    split at h
    · rename_i hs
      cases h
      rw [mem_of_exit hs]
    · rename_i hs hi
      unfold storedFrom at other
      simp only [hs, hi, List.mem_append, not_or] at other
      obtain ⟨here, later⟩ := other
      rw [Sat.ready_eq, after_go] at h
      rw [after_go] at later
      obtain ⟨registers', words', eq, state⟩ := after_eq hs hi Prod.mk
      rw [eq] at h later
      rw [ih ((Sat.ready_eq ..).symm.trans h) later, now_counted, state, mem_of_step hs hi here]
    · cases h

/-- All other bytes are the same at the end. -/
theorem mem_of_storedBy {code : List Encoded} {parts : List Region} {e : Exit} {n index : Nat} {s : State}
    (h : runFor code parts n index s = some e) {address : Word} (other : address ∉ storedBy code parts n index s) :
    e.mem address = s.mem address :=
  (mem_of_storedFrom ((Sat.ready_eq ..).symm.trans h) other).trans (by rw [now_start])

instance (c : Claim) (r : Regs) : Decidable (c.Allows r) := by
  unfold Claim.Allows
  infer_instance

/-- The decidable part of a disagreement: a return address or register differs. -/
def registerDifference (c : Claim) (a b : Exit) : Prop :=
  a.target ≠ b.target ∨ ∃ i : Reg, i ∉ c.mayDiffer ∧ read a.regs i ≠ read b.regs i

instance (c : Claim) (a b : Exit) : Decidable (registerDifference c a b) := by
  unfold registerDifference
  infer_instance

theorem registerDifference_not_agree {c : Claim} {r : Regs} {a b : Exit}
    (h : registerDifference c a b) : ¬ c.Agree r a b := by
  rintro ⟨target, regs, _⟩
  rcases h with h | ⟨i, hi, h⟩
  · exact h target
  · exact h (regs i hi)

instance (e : Exit) : Decidable e.Aligned := by
  unfold Exit.Aligned
  infer_instance

instance (c : Claim) (r : Regs) (address : Word) : Decidable (c.mayDifferAt r address) := by
  unfold Claim.mayDifferAt
  infer_instance

/-- What differs after the two sides: the return address or a register, or else the byte at this address. -/
def Differ (c : Claim) (r : Regs) (a b : Exit) : Option Word → Prop
  | none => registerDifference c a b
  | some address => ¬ c.mayDifferAt r address ∧ a.mem address ≠ b.mem address

instance (c : Claim) (r : Regs) (a b : Exit) (place : Option Word) : Decidable (Differ c r a b place) := by
  unfold Differ
  split <;> infer_instance

theorem Differ.not_agree {c : Claim} {r : Regs} {a b : Exit} {place : Option Word}
    (h : Differ c r a b place) : ¬ c.Agree r a b := by
  cases place with
  | none => exact registerDifference_not_agree h
  | some address => exact fun agree => h.2 (agree.2.2 address h.1)

/--
Whether this input counts, and both sides return within `n` steps to a multiple of four, but do not agree.
The place says where they differ.
-/
def shows (c : Claim) (s : State) (n : Nat) (place : Option Word) : Bool :=
  match runFor c.left (c.parts s.regs) n 0 s, runFor c.right (c.parts s.regs) n 0 s with
  | some a, some b => c.Allows s.regs ∧ a.Aligned ∧ b.Aligned ∧ Differ c s.regs a b place
  | _, _ => false

theorem different_of_shows {c : Claim} {s : State} {n : Nat} {place : Option Word}
    (h : shows c s n place = true) : c.Different := by
  unfold shows at h
  split at h
  · rename_i ha hb
    have ⟨allowed, alignedA, alignedB, different⟩ := of_decide_eq_true h
    exact ⟨s, _, _, allowed, returns_of_runFor ha, returns_of_runFor hb, alignedA, alignedB,
      different.not_agree⟩
  · cases h

/-- The instructions before the first `ret`. `none` means that the code does not get to one. -/
def instructions : List Encoded → Option (List Instr)
  | [] => none
  | w :: rest =>
    match w.decode with
    | none => none
    | some .ret => some []
    | some (.branch ..) | some (.jump ..) | some (.load ..) | some (.store ..) => none
    | some i => (instructions rest).map (i :: ·)

/-- The most steps that this code gets for one input. Without branches and jumps it needs no limit. -/
def stepLimit (code : List Encoded) : Nat :=
  (instructions code).elim searchStepLimit (·.length + 1)

end Matchmark.Prove
