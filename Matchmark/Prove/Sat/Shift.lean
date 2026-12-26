/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Rows
import Lean

/-! # Five stages for shifts

Each stage uses one of the low five bits of the amount. Lean's shift recurrences give the
same results as the processor's masked shifts.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

private theorem lowFive (b : BitVec 32) : b &&& 31#32 = (b.setWidth 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : (31#32) = (BitVec.allOnes 5).setWidth 32 := by decide
  simp only [BitVec.getLsbD_and, h, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, Bool.and_comm]

theorem shiftLeft_five (a b : BitVec 32) :
    a <<< (b &&& 31#32) = BitVec.shiftLeftRec a b 4 := by
  rw [BitVec.shiftLeftRec_eq, lowFive]

theorem shiftRight_five (a b : BitVec 32) :
    a >>> (b &&& 31#32) = BitVec.ushiftRightRec a b 4 := by
  rw [BitVec.ushiftRightRec_eq, lowFive]

theorem signedShiftRight_five (a b : BitVec 32) :
    a.sshiftRight' (b &&& 31#32) = BitVec.sshiftRightRec a b 4 := by
  rw [BitVec.sshiftRightRec_eq, lowFive]

end Matchmark.Prove.Sat
