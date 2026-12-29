/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# Loops without a known limit

A proof about a loop that runs any number of rounds uses a statement that is true each time the loop is at its
start. This file has the lemmas such a proof rests on:

- `Reaches` is a chain of steps from one instruction to another, such as one round of a loop.
- `Returns.of_rounds` shows that one loop returns, from a statement about the rounds that are left.
- `Returns.together` does the same for two loops at once, from a statement that connects them.
- `step_imm`, `step_load` and the others say what one instruction of known code does, so that a round can be
  followed step by step without unfolding `step`.

In both lemmas about loops the statement has a number: how many rounds are left. It gets smaller by one in each
round and is 0 at the end, so the loops end.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/-- From instruction `index` in state `s` the code gets to instruction `index'` in state `s'`, in zero or more
steps. -/
inductive Reaches (code : List Encoded) (parts : List Region) : Nat → State → Nat → State → Prop
  | refl {index : Nat} {s : State} : Reaches code parts index s index s
  | step {index : Nat} {s : State} {index' : Nat} {s' : State} {index'' : Nat} {s'' : State}
      (h : step code parts index s = some (.at index' s')) (rest : Reaches code parts index' s' index'' s'') :
      Reaches code parts index s index'' s''

theorem Reaches.trans {code : List Encoded} {parts : List Region} {index : Nat} {s : State} {index' : Nat}
    {s' : State} {index'' : Nat} {s'' : State} (h : Reaches code parts index s index' s')
    (rest : Reaches code parts index' s' index'' s'') : Reaches code parts index s index'' s'' := by
  induction h with
  | refl => exact rest
  | step h _ ih => exact .step h (ih rest)

/-- Steps to a place from which the code returns: it returns from the start too. -/
theorem Returns.of_reaches {code : List Encoded} {parts : List Region} {e : Exit} {index : Nat} {s : State}
    {index' : Nat} {s' : State} (h : Reaches code parts index s index' s') (rest : Returns code parts e index' s') :
    Returns code parts e index s := by
  induction h with
  | refl => exact rest
  | step h _ ih => exact .step h (ih rest)

/--
One loop returns. `holds n s` says what is true at the start of the loop, at `head`, when `n` rounds are left. A
round leads back to `head` with one round less, and with no round left the code returns with a result that `good`
accepts.
-/
theorem Returns.of_rounds {code : List Encoded} {parts : List Region} {head : Nat}
    (holds : Nat → State → Prop) (good : Exit → Prop)
    (round : ∀ n s, holds (n + 1) s → ∃ s', Reaches code parts head s head s' ∧ holds n s')
    (finish : ∀ s, holds 0 s → ∃ e, Returns code parts e head s ∧ good e) :
    ∀ n s, holds n s → ∃ e, Returns code parts e head s ∧ good e := by
  intro n
  induction n with
  | zero => exact finish
  | succ n ih =>
    intro s h
    obtain ⟨s', there, h'⟩ := round n s h
    obtain ⟨e, returns, ok⟩ := ih s' h'
    exact ⟨e, Returns.of_reaches there returns, ok⟩

/--
Two loops return together. `holds n l r` connects the state `l` of the left loop at `leftHead` with the state `r`
of the right loop at `rightHead` when both have `n` rounds left. A round of each leads back to both starts with one
round less, and with no round left both return with results that `agree` accepts.
-/
theorem Returns.together {left right : List Encoded} {leftParts rightParts : List Region}
    {leftHead rightHead : Nat} (holds : Nat → State → State → Prop) (agree : Exit → Exit → Prop)
    (round : ∀ n l r, holds (n + 1) l r → ∃ l' r', Reaches left leftParts leftHead l leftHead l' ∧
      Reaches right rightParts rightHead r rightHead r' ∧ holds n l' r')
    (finish : ∀ l r, holds 0 l r → ∃ a b, Returns left leftParts a leftHead l ∧
      Returns right rightParts b rightHead r ∧ agree a b) :
    ∀ n l r, holds n l r → ∃ a b, Returns left leftParts a leftHead l ∧
      Returns right rightParts b rightHead r ∧ agree a b := by
  intro n
  induction n with
  | zero => exact finish
  | succ n ih =>
    intro l r h
    obtain ⟨l', r', onLeft, onRight, h'⟩ := round n l r h
    obtain ⟨a, b, ha, hb, ok⟩ := ih l' r' h'
    exact ⟨a, b, Returns.of_reaches onLeft ha, Returns.of_reaches onRight hb, ok⟩

/-! ## One instruction of known code -/

/-- A register after a write: `x0` stays zero. -/
theorem read_write (r : Regs) (i j : Reg) (v : Word) :
    read (write r i v) j = if j = i ∧ j ≠ 0#5 then v else read r j := by
  unfold RV32.read write
  by_cases h0 : j = 0#5 <;> by_cases hi : j = i <;> simp_all

/-- `x0` reads as zero. -/
theorem read_zero (r : Regs) : read r 0#5 = 0#32 := rfl

/-- A shift to the left by two is a product with four. -/
theorem shift_two (k : Word) : k <<< 2 = 4#32 * k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]
  omega

/-- The same, as `slli` calculates it. -/
theorem shift_two' (k : Word) : k <<< (2#32 &&& 31#32) = 4#32 * k :=
  shift_two k

/-- A shift to the left is a product with a power of two. -/
theorem shift_mul (k : Word) (n : Nat) : k <<< n = BitVec.ofNat 32 (2 ^ n) * k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

section Steps

variable {code : List Encoded} {parts : List Region} {index : Nat} {s : State}

theorem step_imm {op : Op} {rd rs1 : Reg} {value : Word}
    (h : code[index]?.bind Encoded.decode = some (.imm op rd rs1 value)) :
    step code parts index s =
      some (.at (index + 1) ⟨write s.regs rd (op.eval (read s.regs rs1) value), s.mem⟩) := by
  simp [step, h, exec]

theorem step_reg {op : Op} {rd rs1 rs2 : Reg}
    (h : code[index]?.bind Encoded.decode = some (.reg op rd rs1 rs2)) :
    step code parts index s =
      some (.at (index + 1) ⟨write s.regs rd (op.eval (read s.regs rs1) (read s.regs rs2)), s.mem⟩) := by
  simp [step, h, exec]

theorem step_load {op : Load} {rd rs1 : Reg} {offset : Word}
    (h : code[index]?.bind Encoded.decode = some (.load op rd rs1 offset))
    (ok : allowed parts (read s.regs rs1 + offset) op.size false = true) :
    step code parts index s = some (.at (index + 1)
      ⟨write s.regs rd (op.extend (readMem s.mem (read s.regs rs1 + offset) op.size)), s.mem⟩) := by
  simp [step, h, ok]

theorem step_lui {rd : Reg} {value : Word} (h : code[index]?.bind Encoded.decode = some (.lui rd value)) :
    step code parts index s = some (.at (index + 1) ⟨write s.regs rd value, s.mem⟩) := by
  simp [step, h, exec]

theorem step_store {op : Store} {rs1 rs2 : Reg} {offset : Word}
    (h : code[index]?.bind Encoded.decode = some (.store op rs1 rs2 offset))
    (ok : allowed parts (read s.regs rs1 + offset) op.size true = true) :
    step code parts index s = some (.at (index + 1)
      ⟨s.regs, writeMem s.mem (read s.regs rs1 + offset) (read s.regs rs2) op.size⟩) := by
  simp [step, h, ok]

theorem step_taken {c : Branch} {a b : Reg} {offset : Word} {index' : Nat}
    (h : code[index]?.bind Encoded.decode = some (.branch c a b offset))
    (yes : c.eval (read s.regs a) (read s.regs b) = true) (there : target code index offset = some index') :
    step code parts index s = some (.at index' s) := by
  simp [step, h, yes, there]

theorem step_not_taken {c : Branch} {a b : Reg} {offset : Word}
    (h : code[index]?.bind Encoded.decode = some (.branch c a b offset))
    (no : c.eval (read s.regs a) (read s.regs b) = false) :
    step code parts index s = some (.at (index + 1) s) := by
  simp [step, h, no]

theorem step_jump {offset : Word} {index' : Nat}
    (h : code[index]?.bind Encoded.decode = some (.jump offset)) (there : target code index offset = some index') :
    step code parts index s = some (.at index' s) := by
  simp [step, h, there]

theorem step_ret (h : code[index]?.bind Encoded.decode = some .ret) :
    step code parts index s = some (.exit ⟨read s.regs 1#5 &&& 0xfffffffe#32, s.regs, s.mem⟩) := by
  simp [step, h]

end Steps

/-! ## Sums of words in memory -/

/--
The sum of the first `count` words of four bytes from `base` on, with the lowest byte first, as a number of 32
bits. The words from number `i` up to number `j` add up to `wordsSum m base j - wordsSum m base i`.
-/
def wordsSum (m : Mem) (base : Word) : Nat → Word
  | 0 => 0#32
  | count + 1 => wordsSum m base count + readMem m (base + 4#32 * BitVec.ofNat 32 count) 4

theorem wordsSum_zero (m : Mem) (base : Word) : wordsSum m base 0 = 0#32 := rfl

theorem wordsSum_succ (m : Mem) (base : Word) (count : Nat) :
    wordsSum m base (count + 1) = wordsSum m base count + readMem m (base + 4#32 * BitVec.ofNat 32 count) 4 :=
  rfl

end Matchmark.Prove
