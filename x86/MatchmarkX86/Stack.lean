/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Jump

/-! What pushes, pops, calls and returns of 8 bytes do. -/
namespace MatchmarkX86
open X86 X86.Insn

variable {P : Unit × Regs → Contents → Prop} {r : Regs} {m : Contents} {env : Sem.Env}

/-- A load gets back what was stored in the same place. -/
theorem read_write (a v : Bits 64) :
    (m.write ((bytesAt a 8).place v)).read 64 (bytesAt a 8) = v :=
  m.read_write_place (loc := bytesAt a 8) (by simp) List.nodup_range' v

/-- A store leaves all other bytes alone. -/
theorem write_elsewhere {a v : Bits 64} {b : PAddr} (h : b ∉ bytesAt a 8) :
    (m.write ((bytesAt a 8).place v)).get b = m.get b := by
  rw [Contents.get_write, written_outside (by rwa [Loc.place_loc])]

/-- The place `delta` bytes from the top of the stack, as an operand -/
abbrev onStack (delta : Bits 64) : Address := ⟨.ss, .regs (some .rsp) none, delta, .b64⟩

theorem offset_onStack (r : Regs) (delta : Bits 64) :
    offset r (onStack delta) = r.gpr.get .rsp + delta := by
  simp [offset, AddrOrigin.value, Address.width, Bits.zext, Size16Up.bits]

theorem stackBits_eq (u : Usual r) : Sem.stackBits r = 64 := by
  simp [Sem.stackBits, u.in64BitMode]

theorem slice_self (x : Bits 64) : Bits.slice x 0 64 = x := by simp [Bits.slice, Bits.zext]

theorem splice_self (x y : Bits 64) : Bits.splice x 0 y = y := by
  rw [Bits.splice, slice_self, BitVec.shiftLeft_zero, zext_self, ← BitVec.xor_assoc,
    BitVec.xor_self, BitVec.zero_xor]

theorem stackOffset_eq (u : Usual r) (delta : Bits 64) :
    Sem.stackOffset delta env r = .ret (r.gpr.get .rsp + delta, r) := by
  change Prog.ret (Bits.zext 64 (Bits.slice _ 0 (Sem.stackBits r)), r) = _
  rw [stackBits_eq u, slice_self, zext_self]

/-- A place on the stack is found like the same operand of any other instruction. -/
theorem locate_onStack (u : Usual r) (delta : Bits 64) (size : Nat) (kind : AccessKind) :
    (Sem.stackOffset delta >>= fun a => Sem.locate .ss a size kind) env r =
      locateMem (onStack delta) size kind env r := by
  have e : effectiveAddress (onStack delta) env r = .ret (offset r (onStack delta), r) := rfl
  rw [locateMem, sem_bind, sem_bind, stackOffset_eq u, e, offset_onStack]

/-- A 64-bit stack pointer is replaced as a whole. -/
theorem setStack_eq (u : Usual r) (v : Bits 64) :
    Sem.setStack v env r = .ret ((), { r with gpr := r.gpr.set .rsp v }) := by
  have e (n : Nat) (h : Sem.stackBits r = n) : Sem.setStack v env r =
      (Sem.usuallyIf .upperRspFree true (n == 32 && r.gpr.get .rsp >>> 32 != 0#64) env r).bind
        fun c => .ret ((), { c.2 with
          gpr := c.2.gpr.set .rsp
            (Bits.splice (if c.1 then 0#64 else r.gpr.get .rsp) 0 (Bits.slice v 0 n)) }) := by
    subst h; rfl
  rw [e 64 (stackBits_eq u), slice_self]
  simp only [splice_self]
  rfl

theorem moveStack_eq (u : Usual r) (delta : Bits 64) :
    Sem.moveStack delta env r =
      .ret ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + delta) }) :=
  setStack_eq u _

/-- Pushing 8 bytes stores them below the top of the stack and moves RSP there. -/
theorem ends_pushValue (u : Usual r) (v : Bits 64)
    (f : Fits r (r.gpr.get .rsp - 8#64) .b64) :
    Ends P (Sem.pushValue v env r) m ↔
      P ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp - 8#64) })
        (m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place v)) := by
  have o : offset r (onStack (-8#64)) = r.gpr.get .rsp - 8#64 := by
    rw [offset_onStack, BitVec.sub_eq_add_neg]
  have e : Sem.pushValue v env r =
      (writeMem .b64 (onStack (-8#64)) v env r).bind fun x => Sem.moveStack (-8#64) env x.2 := by
    rw [writeMem, sem_bind, ← locate_onStack u]
    exact (Prog.bind_assoc _ _ _).symm
  rw [e, Ends.bind, ends_writeMem u (by decide) (by decide) (o ▸ f), o]
  dsimp only
  rw [moveStack_eq u, ← BitVec.sub_eq_add_neg]
  rfl

/-- Popping 8 bytes loads them from the top of the stack and moves RSP behind them. -/
theorem ends_popValue {P : Bits 64 × Regs → Contents → Prop} (u : Usual r)
    (f : Fits r (r.gpr.get .rsp) .b64) :
    Ends P (Sem.popValue 64 env r) m ↔
      P (m.read 64 (bytesAt (r.gpr.get .rsp) 8),
        { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8#64) }) m := by
  have o : offset r (onStack 0#64) = r.gpr.get .rsp := by
    rw [offset_onStack, BitVec.add_zero]
  have e : Sem.popValue 64 env r = (readMem .b64 (onStack 0#64) env r).bind fun x =>
      (Sem.moveStack 8#64 env x.2).bind fun y => .ret (x.1, y.2) := by
    rw [readMem, sem_bind, ← locate_onStack u, Prog.bind_assoc]
    exact (Prog.bind_assoc _ _ _).symm
  rw [e, Ends.bind, ends_readMem u (by decide) (by decide) (o.symm ▸ f), o]
  dsimp only
  rw [moveStack_eq u]
  rfl

/-- `push` of a register. Pushing RSP stores the value from before. -/
theorem ends_push (u : Usual r) (g : Gpr) (f : Fits r (r.gpr.get .rsp - 8#64) .b64) :
    Ends P ((Instr.stack (.push .b64 (.reg (.low g)))).dispatch env r) m ↔
      P ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp - 8#64) })
        (m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place (r.gpr.get g))) := by
  have e : (Instr.stack (.push .b64 (.reg (.low g)))).dispatch env r =
      Sem.pushValue (Bits.zext 64 (r.gpr.get g)) env r := rfl
  rw [e, zext_self, ends_pushValue u _ f]

/-- `pop` into a register. After `pop rsp`, RSP is the value from the stack. -/
theorem ends_pop (u : Usual r) (g : Gpr) (f : Fits r (r.gpr.get .rsp) .b64) :
    Ends P ((Instr.stack (.pop .b64 (.reg (.low g)))).dispatch env r) m ↔
      P ((), { r with
        gpr := (r.gpr.set .rsp (r.gpr.get .rsp + 8#64)).set g
          (m.read 64 (bytesAt (r.gpr.get .rsp) 8)) }) m := by
  have e : (Instr.stack (.pop .b64 (.reg (.low g)))).dispatch env r =
      (Sem.popValue 64 env r).bind fun x =>
        .ret ((), { x.2 with gpr := x.2.gpr.set g (Bits.zext 64 x.1) }) := rfl
  rw [e, Ends.bind, ends_popValue u f, zext_self]
  rfl

/-- The registers once the stack pointer is `v` -/
abbrev withRsp (r : Regs) (v : Bits 64) : Regs := { r with gpr := r.gpr.set .rsp v }

theorem Usual.withRsp (u : Usual r) (v : Bits 64) : Usual (withRsp r v) := ⟨u.1, u.2, u.3, u.4, u.5, u.6⟩

/-- What is to be done before a fault is left out if there is none. -/
theorem beforeFault_eq {check before : Sem Unit} (h : check env r = .ret ((), r)) :
    Sem.beforeFault check before env r = .ret ((), r) := by
  simp [Sem.beforeFault, Sem.onFault, Sem.attempt, Sem.detach, sem_bind, sem_map, h, Prog.bind,
    Sem.lift, Prog.attempt, Sem.regs, Sem.modifyRegs]

/-- A choice about a step that does nothing does not matter. -/
theorem ends_unlessShown {d : Choice} {x : Sem Unit} (h : x env r = .ret ((), r)) :
    Ends P (Sem.unlessShown d x env r) m ↔ P ((), r) m := by
  have e (b : Bool) : Sem.when (!b) x env r = .ret ((), r) := by cases b <;> first | exact h | rfl
  change (∀ b : Bool, Ends P (Sem.when (!b) x env r) m) ↔ _
  simp only [e, Ends, forall_const]

/-- Without a shadow stack there is nothing to undo. -/
theorem popAtFault_eq (shadow : r.shadowActive = false) (sz : Size) (check : Sem Unit) :
    popAtFault sz check env r = .ret ((), r) := by
  change Sem.when (r.shadowActive && _) _ env r = _
  rw [shadow]; rfl

/-- Without a shadow stack, the return address is only pushed. -/
theorem pushReturn_eq (shadow : r.shadowActive = false) (b : Bool) (guard : Sem Unit) :
    pushReturn .b64 b guard env r =
      (guard env r).bind fun x => Sem.pushValue r.rip env x.2 := by
  change (if b && r.shadowActive then _ else guard >>= fun _ => Sem.pushValue (Bits.zext 64 r.rip) :
    Sem Unit) env r = _
  rw [shadow, Bool.and_false, zext_self]; rfl

/-- `call` by a distance from the next instruction, whose address it pushes. There is no shadow
stack. -/
theorem ends_call (u : Usual r) (shadow : r.shadowActive = false) {distance : Bits 64}
    (f : Fits r (r.gpr.get .rsp - 8#64) .b64) (c : Reachable r (r.rip + distance)) :
    Ends P ((Instr.branch (.call .b64 distance)).dispatch env r) m ↔
      P ((), { r with
        rip := r.rip + distance
        gpr := r.gpr.set .rsp (r.gpr.get .rsp - 8#64) })
        (m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place r.rip)) := by
  have e : (Instr.branch (.call .b64 distance)).dispatch env r =
      callTo .b64 (Bits.zext 64 (r.rip + distance)) (distance != 0#64) env r := rfl
  rw [e, zext_self]
  change Ends P ((pushReturn .b64 _ _ env r).bind fun x =>
    (popAtFault .b64 _ env x.2).bind fun y =>
      Sem.jump (Bits.zext 64 (r.rip + distance)) env y.2) m ↔ _
  rw [pushReturn_eq shadow, Ends.bind, Ends.bind, zext_self,
    ends_unlessShown (beforeFault_eq (checkTarget_eq u c)), ends_pushValue u _ f,
    popAtFault_eq (r := withRsp r _) shadow]
  exact ends_jump (u.withRsp _) c

/-- `ret` to the address on top of the stack. There is no shadow stack. -/
theorem ends_ret (u : Usual r) (shadow : r.shadowActive = false)
    (f : Fits r (r.gpr.get .rsp) .b64)
    (c : Reachable r (m.read 64 (bytesAt (r.gpr.get .rsp) 8))) :
    Ends P ((Instr.branch (.ret .b64 0#16)).dispatch env r) m ↔
      P ((), { r with
        rip := m.read 64 (bytesAt (r.gpr.get .rsp) 8)
        gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8#64) }) m := by
  have p : popReturn .b64 env r = Sem.popValue 64 env r := by
    change (if r.shadowActive then _ else Sem.popValue 64 : Sem (Bits 64)) env r = _
    rw [shadow]; rfl
  change Ends P ((popReturn .b64 env r).bind fun t =>
    (Sem.jump (Bits.zext 64 t.1) env t.2).bind fun y => Sem.moveStack 0#64 env y.2) m ↔ _
  rw [p, Ends.bind, ends_popValue u f, Ends.bind]
  dsimp only
  rw [zext_self, ends_jump (u.withRsp _) c, moveStack_eq ((u.withRsp _).at _), BitVec.add_zero,
    withRsp, Table.set_get]
  exact Iff.rfl

end MatchmarkX86
