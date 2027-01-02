/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Memory

/-! What jumps to a fixed address do. -/
namespace MatchmarkX86
open X86 X86.Insn

variable {P : Unit × Regs → Contents → Prop} {r : Regs} {m : Contents} {env : Sem.Env}

/-- A jump to this address does not fault. -/
abbrev Reachable (r : Regs) (target : Bits 64) : Prop :=
  Segmentation.canonicalRange r target 1 = true

theorem Reachable.at {target : Bits 64} (c : Reachable r target) (rip : Bits 64) :
    Reachable { r with rip := rip } target := c

/-- The check lets a good target pass. -/
theorem checkTarget_eq (u : Usual r) {target : Bits 64} (c : Reachable r target) :
    Sem.checkTarget target env r = .ret ((), r) := by
  have l : Sem.linearAddress .cs target 1 .execute env r = .ret (target, r) :=
    linear_eq (a := .inReg .cs .rax .b64) (sz := .b8) u (by decide) (by decide)
      ⟨c, Nat.mod_one _⟩
  change (Sem.linearAddress .cs target 1 .execute env r).bind _ = _
  rw [l]; rfl

theorem ends_jump (u : Usual r) {target : Bits 64} (c : Reachable r target) :
    Ends P (Sem.jump target env r) m ↔ P ((), { r with rip := target }) m := by
  change Ends P ((Sem.checkTarget target env r).bind _) m ↔ _
  rw [checkTarget_eq u c]; rfl

/-- `jmp` by a distance from the next instruction -/
theorem ends_jmp (u : Usual r) {distance : Bits 64} (c : Reachable r (r.rip + distance)) :
    Ends P ((Instr.branch (.jmp .b64 distance)).dispatch env r) m ↔
      P ((), { r with rip := r.rip + distance }) m := by
  have e : (Instr.branch (.jmp .b64 distance)).dispatch env r =
      Sem.jump (Bits.zext 64 (Bits.zext 64 (r.rip + distance))) env r := rfl
  rw [e, zext_self, zext_self, ends_jump u c]

/-- `je`, `jne` and the like -/
theorem ends_jcc (u : Usual r) {cond : Cond} {distance : Bits 64}
    (c : Reachable r (r.rip + distance)) :
    Ends P ((Instr.branch (.jcc cond .b64 distance)).dispatch env r) m ↔
      if cond.holds r.flags then P ((), { r with rip := r.rip + distance }) m else P ((), r) m := by
  have e : (Instr.branch (.jcc cond .b64 distance)).dispatch env r =
      jumpIf (cond.holds r.flags) .b64 distance env r := rfl
  rw [e]
  cases cond.holds r.flags
  · exact Iff.rfl
  · have l := u.in64BitMode
    have j : jumpIf true .b64 distance env r =
        Sem.jump (Bits.zext 64 (Bits.zext 64 (r.rip + distance))) env r := by
      simp [jumpIf, Sem.when, sem_bind, sem_pure, Sem.regs, Prog.bind, l, Sem.whenShownIf, jumpTo,
        relativeTarget]
    rw [j, zext_self, zext_self, ends_jump u c]
    exact Iff.rfl

end MatchmarkX86
