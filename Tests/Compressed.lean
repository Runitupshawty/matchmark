/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Suite

/-!
Proofs about where a branch leads in code with instructions of 16 and 32 bits. They are checked when this
file is compiled.
-/

namespace Tests.Compressed

open Matchmark RV32

/-- At which byte the instruction with this number starts. -/
def start (code : List Encoded) (index : Nat) : Nat := ((code.take index).map Encoded.size).sum

theorem size_pos (i : Encoded) : 0 < i.size := by cases i <;> simp [Encoded.size]

/-- `startingAt` finds an instruction exactly if it starts at this byte. So it never finds a middle. -/
theorem startingAt_iff (code : List Encoded) (byte index : Nat) :
    startingAt code byte = some index ↔ index < code.length ∧ start code index = byte := by
  induction code generalizing byte index with
  | nil => simp [startingAt]
  | cons i rest ih =>
    have pos := size_pos i
    cases byte with
    | zero =>
      cases index with
      | zero => simp [startingAt, start]
      | succ n => simp [startingAt, start]; omega
    | succ b =>
      cases index with
      | zero => simp [startingAt, start]
      | succ n =>
        have := ih (b + 1 - i.size) n
        simp only [start] at this
        by_cases h : b + 1 < i.size
        · simp [startingAt, start, h]; omega
        · simp only [startingAt, h, ite_false, Option.map_eq_some_iff, Nat.add_right_cancel_iff,
            exists_eq_right, this, start, List.take_succ_cons, List.map_cons, List.sum_cons,
            List.length_cons]
          omega

/-- Where a branch leads, said without `startingAt`. -/
theorem target_iff (code : List Encoded) (index to : Nat) (offset : Word) :
    target code index offset = some to ↔
      to < code.length ∧ (start code to : Int) = start code index + offset.toInt := by
  have h := startingAt_iff code ((start code index : Int) + offset.toInt).toNat to
  show (if (start code index : Int) + offset.toInt ≥ 0 then
    startingAt code ((start code index : Int) + offset.toInt).toNat else none) = some to ↔ _
  split
  · rw [h]; omega
  · simp; omega

theorem start_words (code : List Word) (index : Nat) (h : index ≤ code.length) :
    start (code.map .word) index = 4 * index := by
  induction code generalizing index with
  | nil => simp at h; subst h; rfl
  | cons w rest ih =>
    cases index with
    | zero => rfl
    | succ n =>
      have := ih n (by simpa using h)
      simp only [start, List.map_cons, List.take_succ_cons, List.sum_cons, Encoded.size] at *
      omega

/-- In code with only 32-bit instructions, every branch leads where it led before there were 16-bit ones. -/
theorem target_words (code : List Word) (index : Nat) (offset : Word) (h : index < code.length) :
    target (code.map .word) index offset =
      let byte : Int := 4 * (index : Int) + offset.toInt
      if byte ≥ 0 ∧ byte % 4 = 0 ∧ byte / 4 < code.length then some (byte / 4).toNat else none := by
  apply Option.ext
  intro to
  rw [target_iff, start_words code index (by omega)]
  simp only [List.length_map]
  constructor
  · rintro ⟨inside, same⟩
    rw [start_words code to (by omega)] at same
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  · intro found
    split at found
    · cases found
      refine ⟨by omega, ?_⟩
      rw [start_words code _ (by omega)]
      omega
    · cases found

end Tests.Compressed
