/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean
import Matchmark.Trusted.Claim

/-! Lemmas and tactics for the proofs that `Matchmark/Prove/Equivalent.lean` writes. -/

set_option autoImplicit false

namespace Matchmark.Prove.Symbolic

open RV32

theorem run_step {w : Word} {rest : List Word} {r : Regs} {i : Instr}
    (h : decode w = some i) (hi : i ≠ .ret) : run (w :: rest) r = run rest (exec r i) := by
  cases i <;> simp_all [run]

theorem run_ret {w : Word} {r : Regs} (h : decode w = some .ret) :
    run [w] r = some ⟨read r 1#5 &&& 0xfffffffe#32, r⟩ := by
  simp [run, h]

/-- A write leaves every other register as it was. -/
theorem read_write_other {r : Regs} {i j : Reg} {v : Word} (h : i ≠ j) :
    read (write r j v) i = read r i := by
  simp [RV32.read, write, h]

/-- A limit as a statement about 32-bit numbers instead of natural numbers, as tactics like it. -/
theorem holds_below {r : Regs} {reg : Reg} {value : Word} :
    (Cond.below reg value).Holds r ↔ read r reg < value :=
  BitVec.lt_def.symm

theorem holds_eq {r : Regs} {reg : Reg} {value : Word} :
    (Cond.eq reg value).Holds r ↔ read r reg = value :=
  .rfl

/-- Two ways to negate a number. -/
theorem neg_eq_xor (x : Word) : -x = (x ^^^ 0xffffffff#32) + 1#32 := by
  rw [BitVec.neg_eq_not_add]
  congr 1
  exact (BitVec.xor_allOnes (x := x)).symm

open Lean Elab Tactic in
/--
Runs a tactic. Getting too deep or running out of time counts as an ordinary failure, so that
`first` goes on with the next one.
-/
elab "safely " t:tactic : tactic =>
  tryCatchRuntimeEx (evalTactic t) fun _ => throwError "the tactic did not get to an end"

/-- Proves an equation in a way that Lean's kernel can check, or leaves it as it is. -/
macro "settle" : tactic => `(tactic| first
  | (solve
      | rfl
      | exact neg_eq_xor _
      | safely bv_normalize
      | safely bv_omega
      | safely grind
      | safely ac_rfl)
  | skip)

end Matchmark.Prove.Symbolic
