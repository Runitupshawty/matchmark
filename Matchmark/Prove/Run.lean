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
difference is shown. A loop of 4094 steps took 52 seconds for the whole comparison, with all the
judge's checkers, on a busy computer.
-/
def searchStepLimit : Nat := 4096

/-- The register that an instruction writes, if it writes one. -/
private def written : Instr → Option Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd _ | .load _ rd .. => some rd
  | .branch .. | .jump .. | .store .. | .ret => none

/--
The state in which these registers and bytes of memory are different from the start. Lean's kernel finds
something in such a table quickly, however many steps were before.
-/
private def now (start : State) (registers bytes : Index (Nat × Nat)) : State where
  regs i := match registers.find i.toNat with
    | some value => .ofNat 32 value
    | none => start.regs i
  mem address := match bytes.find address.toNat with
    | some value => .ofNat 8 value
    | none => start.mem address

/-- The table with so many bytes of memory from this address on. -/
private def withBytes (mem : Mem) : (count : Nat) → (address : Word) → Index (Nat × Nat) → Index (Nat × Nat)
  | 0, _, bytes => bytes
  | count + 1, address, bytes =>
    ready address.toNat fun number => ready (mem address).toNat fun value =>
      (bytes.put value number).ready fun bytes => withBytes mem count (address + 1#32) bytes

/-- `go` with the tables after this instruction, which has led to the state `s`. -/
private def after {α : Type} (i : Instr) (s : State) (registers bytes : Index (Nat × Nat))
    (go : Index (Nat × Nat) → Index (Nat × Nat) → α) : α :=
  match i with
  | .store op base _ offset =>
    (withBytes s.mem op.size (read s.regs base + offset) bytes).ready fun bytes => go registers bytes
  | i =>
    match written i with
    | some rd => ready (s.regs rd).toNat fun value =>
      (registers.put value rd.toNat).ready fun registers => go registers bytes
    | none => go registers bytes

private def runFrom (code : List Encoded) (parts : List Region) (start : State) :
    Nat → Nat → Index (Nat × Nat) → Index (Nat × Nat) → Option Exit
  | 0, _, _, _ => none
  | n + 1, index, registers, bytes =>
    match step code parts index (now start registers bytes), code[index]?.bind Encoded.decode with
    | some (.exit e), _ => some e
    | some (.at next s), some i =>
      ready next fun next => after i s registers bytes fun registers bytes =>
        runFrom code parts start n next registers bytes
    | _, _ => none

/--
Takes at most `n` steps, with these parts of memory. `none` means that the code did not return within them, or
that it got to something that the model does not cover, such as a load from another address.
-/
def runFor (code : List Encoded) (parts : List Region) (n index : Nat) (s : State) : Option Exit :=
  runFrom code parts s n index (.lists 5) .empty

private theorem now_start (s : State) : now s (.lists 5) .empty = s := by
  have nothing (depth i : Nat) : (Index.lists depth : Index (Nat × Nat)).find i = none := by
    simpa [Index.ofList] using Index.find_ofList depth [] i
  simp [now, Index.empty, nothing]

/-- An instruction changes only the register that it writes. -/
private theorem regs_of_step {code : List Encoded} {parts : List Region} {index next : Nat} {before s : State}
    {i : Instr} (h : step code parts index before = some (.at next s))
    (hi : code[index]?.bind Encoded.decode = some i) (reg : Reg) (other : written i ≠ some reg) :
    s.regs reg = before.regs reg := by
  have kept (rd : Reg) (value : Word) (ne : rd ≠ reg) : write before.regs rd value reg = before.regs reg := by
    simp [write, Ne.symm ne]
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
    · cases h; exact kept rd _ fun e => other (e ▸ rfl)
    · cases h
  | store op rs1 rs2 offset =>
    simp only at h
    split at h
    · cases h; rfl
    · cases h
  | ret => cases h
  | reg op rd rs1 rs2 => cases h; exact kept rd _ fun e => other (e ▸ rfl)
  | imm op rd rs1 value => cases h; exact kept rd _ fun e => other (e ▸ rfl)
  | lui rd value => cases h; exact kept rd _ fun e => other (e ▸ rfl)

/-- Only a store changes memory, and only the bytes that it stores to. -/
private theorem mem_of_step {code : List Encoded} {parts : List Region} {index next : Nat} {before s : State}
    {i : Instr} (h : step code parts index before = some (.at next s))
    (hi : code[index]?.bind Encoded.decode = some i) (address : Word)
    (other : ∀ op base source offset k, i = .store op base source offset → k < op.size →
      address ≠ read s.regs base + offset + .ofNat 32 k) :
    s.mem address = before.mem address := by
  unfold step at h
  simp only [hi] at h
  cases i with
  | store op rs1 rs2 offset =>
    simp only at h
    split at h
    · cases h; exact write_other _ _ _ _ _ fun k hk => other op rs1 rs2 offset k rfl hk
    · cases h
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
    · cases h; rfl
    · cases h
  | ret => cases h
  | reg op rd rs1 rs2 => cases h; rfl
  | imm op rd rs1 value => cases h; rfl
  | lui rd value => cases h; rfl

private theorem mem_withBytes {start : State} {registers : Index (Nat × Nat)} (mem : Mem) (count : Nat)
    (first : Word) (bytes : Index (Nat × Nat))
    (h : ∀ address, (∀ k, k < count → address ≠ first + .ofNat 32 k) →
      (now start registers bytes).mem address = mem address) (address : Word) :
    (now start registers (withBytes mem count first bytes)).mem address = mem address := by
  induction count generalizing first bytes with
  | zero => exact h address fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ count ih =>
    simp only [withBytes, Sat.ready_eq, Index.ready_eq]
    refine ih _ _ fun address' others => ?_
    simp only [now, Index.find_put]
    by_cases e : address' = first
    · simp [e]
    · rw [ite_eq_right fun same => e (BitVec.eq_of_toNat_eq same)]
      refine h address' fun k hk => ?_
      cases k with
      | zero => simpa using e
      | succ k => rw [add_next]; exact others k (Nat.lt_of_succ_lt_succ hk)

private theorem after_eq {α : Type} {code : List Encoded} {parts : List Region} {index next : Nat}
    {start s : State} {i : Instr} {registers bytes : Index (Nat × Nat)}
    (h : step code parts index (now start registers bytes) = some (.at next s))
    (hi : code[index]?.bind Encoded.decode = some i) (go : Index (Nat × Nat) → Index (Nat × Nat) → α) :
    ∃ registers' bytes', after i s registers bytes go = go registers' bytes' ∧
      now start registers' bytes' = s := by
  have same {registers' bytes' : Index (Nat × Nat)}
      (regs : ∀ reg, (now start registers' bytes').regs reg = s.regs reg)
      (mem : ∀ address, (now start registers' bytes').mem address = s.mem address) :
      now start registers' bytes' = s := by
    cases s
    exact congr (congrArg State.mk (funext regs)) (funext mem)
  unfold after
  split
  · rename_i op base source offset
    refine ⟨registers, _, Index.ready_eq .., same (fun reg => (regs_of_step h hi reg nofun).symm) ?_⟩
    refine mem_withBytes _ _ _ _ fun address others => (mem_of_step h hi address ?_).symm
    intro op' base' source' offset' k e hk
    cases e
    exact others k hk
  · rename_i other
    have mem (address : Word) : (now start registers bytes).mem address = s.mem address :=
      (mem_of_step h hi address fun op base source offset _ e => absurd e (other op base source offset)).symm
    split
    · rename_i rd hrd
      simp only [Sat.ready_eq, Index.ready_eq]
      refine ⟨_, _, rfl, same (fun reg => ?_) mem⟩
      simp only [now, Index.find_put]
      by_cases e : reg = rd
      · simp [e]
      · rw [ite_eq_right fun same => e (BitVec.eq_of_toNat_eq same)]
        exact (regs_of_step h hi reg fun e' => e (Option.some.inj (e'.symm.trans hrd))).symm
    · rename_i hrd
      exact ⟨_, _, rfl, same (fun reg => (regs_of_step h hi reg (hrd ▸ nofun)).symm) mem⟩

private theorem returns_of_runFrom {code : List Encoded} {parts : List Region} {start : State} {e : Exit}
    {n index : Nat} {registers bytes : Index (Nat × Nat)}
    (h : runFrom code parts start n index registers bytes = some e) :
    Returns code parts e index (now start registers bytes) := by
  induction n generalizing index registers bytes with
  | zero => cases h
  | succ n ih =>
    unfold runFrom at h
    split at h
    · rename_i hs
      cases h
      exact .ret hs
    · rename_i hs hi
      rw [Sat.ready_eq] at h
      obtain ⟨registers', bytes', eq, state⟩ := after_eq hs hi fun registers bytes =>
        runFrom code parts start n _ registers bytes
      rw [eq] at h
      exact .step hs (state ▸ ih h)
    · cases h

/-- Such a run is one of the model. -/
theorem returns_of_runFor {code : List Encoded} {parts : List Region} {e : Exit} {n index : Nat} {s : State}
    (h : runFor code parts n index s = some e) : Returns code parts e index s :=
  now_start s ▸ returns_of_runFrom h

/-- The addresses that this instruction stores to, if it leads to the state `s`. -/
private def storedAt (s : State) : Instr → List Word
  | .store op base _ offset => (List.range op.size).map fun k => read s.regs base + offset + .ofNat 32 k
  | _ => []

private def storedFrom (code : List Encoded) (parts : List Region) (start : State) :
    Nat → Nat → Index (Nat × Nat) → Index (Nat × Nat) → List Word
  | 0, _, _, _ => []
  | n + 1, index, registers, bytes =>
    match step code parts index (now start registers bytes), code[index]?.bind Encoded.decode with
    | some (.at next s), some i =>
      storedAt s i ++ after i s registers bytes fun registers bytes =>
        storedFrom code parts start n next registers bytes
    | _, _ => []

/-- The addresses of all bytes that such a run stores to, once for each time. -/
def storedBy (code : List Encoded) (parts : List Region) (n index : Nat) (s : State) : List Word :=
  storedFrom code parts s n index (.lists 5) .empty

private theorem after_go {α : Type} (i : Instr) (s : State) (registers bytes : Index (Nat × Nat))
    (go : Index (Nat × Nat) → Index (Nat × Nat) → α) :
    after i s registers bytes go =
      go (after i s registers bytes Prod.mk).1 (after i s registers bytes Prod.mk).2 := by
  unfold after
  split
  · simp only [Index.ready_eq]
  · split <;> simp only [Sat.ready_eq, Index.ready_eq]

private theorem mem_of_exit {code : List Encoded} {parts : List Region} {index : Nat} {before : State} {e : Exit}
    (h : step code parts index before = some (.exit e)) : e.mem = before.mem := by
  unfold step at h
  simp only at h
  split at h
  case h_6 => cases h; rfl
  all_goals (repeat' split at h) <;> simp at h

private theorem mem_of_storedFrom {code : List Encoded} {parts : List Region} {start : State} {e : Exit}
    {n index : Nat} {registers bytes : Index (Nat × Nat)}
    (h : runFrom code parts start n index registers bytes = some e) {address : Word}
    (other : address ∉ storedFrom code parts start n index registers bytes) :
    e.mem address = (now start registers bytes).mem address := by
  induction n generalizing index registers bytes with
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
      obtain ⟨registers', bytes', eq, state⟩ := after_eq hs hi Prod.mk
      rw [eq] at h later
      rw [ih h later, state]
      refine mem_of_step hs hi address fun op base source offset k same hk e => here ?_
      subst same
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, e.symm⟩
    · cases h

/-- All other bytes are the same at the end. -/
theorem mem_of_storedBy {code : List Encoded} {parts : List Region} {e : Exit} {n index : Nat} {s : State}
    (h : runFor code parts n index s = some e) {address : Word} (other : address ∉ storedBy code parts n index s) :
    e.mem address = s.mem address :=
  (mem_of_storedFrom h other).trans (by rw [now_start])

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
