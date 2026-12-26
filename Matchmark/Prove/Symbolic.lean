/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim
import Lean

namespace Matchmark.Prove.Symbolic
open Matchmark.RV32

/-- A write leaves every other register unchanged. -/
theorem read_write_other {r : Regs} {i j : Reg} {v : Word} (h : i ≠ j) :
    read (write r j v) i = read r i := by
  simp [RV32.read, write, h]

/-- Two standard forms of two's-complement negation. -/
theorem neg_eq_xor (x : Word) : -x = (x ^^^ 0xffffffff#32) + 1#32 := by
  rw [BitVec.neg_eq_not_add]
  congr 1
  exact (BitVec.xor_allOnes (x := x)).symm

theorem run_step {w rest r i} (h : decode w = some i) (hi : i ≠ .ret) :
    run (w :: rest) r = run rest (exec r i) := by
  cases i <;> simp_all [run]

theorem run_ret {w r} (h : decode w = some .ret) :
    run [w] r = some ⟨read r 1#5 &&& 0xfffffffe#32, r⟩ := by
  simp [run, h]

end Matchmark.Prove.Symbolic
