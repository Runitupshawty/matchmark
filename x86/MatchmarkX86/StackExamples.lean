/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Stack
import MatchmarkX86.Examples

/-! Claims about code that uses the stack, with their proofs. -/
namespace MatchmarkX86.Examples
open X86 X86.Insn

/-- The 8 bytes below the stack pointer -/
def below (r : Regs) (a : PAddr) : Prop := a ∈ bytesAt (r.gpr.get .rsp - 8#64) 8

/-- RSP holds a multiple of 8, and the 8 bytes below it have canonical addresses. -/
def slot (r : Regs) : Prop := Fits r (r.gpr.get .rsp - 8#64) .b64

/-- `push rdi; pop rax` against `mov rax, rdi`. The left side leaves a copy of RDI below the stack
pointer. -/
def pushPop : Claim where
  left := [[0x57], [0x58]]
  right := [[0x48, 0x89, 0xF8]]
  assume r _ := slot r
  flags := [.cf, .pf, .af, .zf, .sf, .of]
  scratch := below

/-- The same, where the bytes below the stack pointer matter -/
def pushPopSeen : Claim := { pushPop with scratch := fun _ _ => False }

/-- `call f; jmp end; f: mov rax, rdi; ret; end:` against `mov rax, rdi` -/
def callCopy : Claim where
  left := [[0xE8, 2, 0, 0, 0], [0xEB, 4], [0x48, 0x89, 0xF8], [0xC3]]
  right := [[0x48, 0x89, 0xF8]]
  assume r _ := slot r ∧ r.shadowActive = false ∧ Reachable r (r.rip + 5#64) ∧
    Reachable r (r.rip + 7#64) ∧ Reachable r (r.rip + 11#64)
  flags := [.cf, .pf, .af, .zf, .sf, .of]
  scratch := below

/-- The same, where the function copies RSI: `mov rax, rsi` -/
def callWrong : Claim :=
  { callCopy with left := [[0xE8, 2, 0, 0, 0], [0xEB, 4], [0x48, 0x89, 0xF0], [0xC3]] }

theorem push_rdi : decode [0x57] = some (.stack (.push .b64 (.reg (.low .rdi)))) := by
  decide +kernel
theorem pop_rax : decode [0x58] = some (.stack (.pop .b64 (.reg (.low .rax)))) := by
  decide +kernel

theorem start_slot : slot start := ⟨by decide +kernel, by decide +kernel⟩

/-- What fits still does after RSP moved to it. -/
theorem fits_rsp {r : Regs} {a : Bits 64} (f : Fits r a .b64) (rip : Bits 64) :
    Fits { next r [] with rip := rip, gpr := r.gpr.set .rsp a }
      ((r.gpr.set .rsp a).get .rsp) .b64 := by
  rw [Table.get_set_self]; exact ⟨f.1, f.2⟩

/-- Both sides of `pushPop`: RAX gets RDI, and the left one also stores RDI below the stack
pointer. -/
theorem pushPop_both {P : Regs → Regs → Contents → Contents → Prop} {cpu : CpuModel} {r : Regs}
    {m : Contents} (u : Usual r) (f : slot r)
    (h : ∀ x y, P { next r [] with rip := x, gpr := r.gpr.set .rax (r.gpr.get .rdi) }
      { next r [] with rip := y, gpr := r.gpr.set .rax (r.gpr.get .rdi) }
      (m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place (r.gpr.get .rdi))) m) :
    pushPop.Both P cpu r m := by
  have mode := u.in64BitMode
  refine finishes_step 0 push_rdi rfl (by rip) (by exact mode)
    ((ends_push (usual_next u _) .rdi ⟨f.1, f.2⟩).2 ?_)
  refine finishes_step 1 pop_rax rfl (by rip) (by exact mode) ((ends_pop ?_ .rax ?_).2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact fits_rsp f _
  refine finishes_end (by rip) (finishes_step 0 mov_rax_rdi rfl (by rip) (by exact mode)
    ((ends_mov64 _ _).2 (finishes_end (by rip) ?_)))
  dsimp only
  rw [Table.get_set_self, read_write, BitVec.sub_add_cancel, Table.set_set, Table.set_get]
  exact h _ _

theorem pushPop_equivalent : pushPop.Equivalent := by
  refine ⟨⟨start, default, start_usual, start_slot⟩, fun cpu r m u f => pushPop_both u f fun _ _ => ?_⟩
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ h => write_elsewhere h⟩

/-- Memory starts with a 1 in the 8 bytes below the stack pointer, and `push` stores 0 there. -/
theorem pushPopSeen_different : pushPopSeen.Different := by
  refine ⟨plain.cpu, start, Table.set default (start.gpr.get .rsp - 8#64).toNat 1#8, start_usual,
    start_slot, pushPop_both start_usual start_slot fun _ _ h => ?_⟩
  exact absurd (h.2.2.2.2 (start.gpr.get .rsp - 8#64).toNat id) (by decide +kernel)

theorem call_2 : decode [0xE8, 2, 0, 0, 0] = some (.branch (.call .b64 2#64)) := by decide +kernel
theorem jmp_4 : decode [0xEB, 4] = some (.branch (.jmp .b64 4#64)) := by decide +kernel
theorem ret_near : decode [0xC3] = some (.branch (.ret .b64 0#16)) := by decide +kernel

/-- The left side of `callCopy` and `callWrong`: the function copies `g` to RAX. The return address
stays below the stack pointer. -/
theorem finishes_call {P : Regs → Contents → Prop} {cpu : CpuModel} {r : Regs} {m : Contents}
    {g : Gpr} {op : Byte} (d : decode [0x48, 0x89, op] = some (mov64 .rax g)) (other : g ≠ .rsp)
    (u : Usual r) (h : callCopy.assume r default)
    (done : ∀ rip, P { next r [] with rip := rip, gpr := r.gpr.set .rax (r.gpr.get g) }
      (m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place (r.rip + 5#64)))) :
    Runs P cpu [[0xE8, 2, 0, 0, 0], [0xEB, 4], [0x48, 0x89, op], [0xC3]] r m := by
  obtain ⟨f, shadow, c5, c7, c11⟩ := h
  have mode := u.in64BitMode
  have back : (m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place (r.rip + 5#64))).read 64
      (bytesAt (r.gpr.get .rsp - 8#64) 8) = r.rip + 5#64 := read_write _ _
  have gprs : ((r.gpr.set .rsp (r.gpr.get .rsp - 8#64)).set .rax
      ((r.gpr.set .rsp (r.gpr.get .rsp - 8#64)).get g)).set .rsp
        (r.gpr.get .rsp - 8#64 + 8#64) = r.gpr.set .rax (r.gpr.get g) := by
    rw [BitVec.sub_add_cancel, Table.get_set', ite_eq_right other]
    exact Table.ext _ _ fun k => by cases k <;> rfl
  refine finishes_step 0 call_2 rfl (by rip) (by exact mode) ((ends_call ?_ ?_ ?_ ?_).2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact shadow
  · exact ⟨f.1, f.2⟩
  · change Reachable r (r.rip + 5#64 + 2#64)
    rw [BitVec.add_assoc]; exact c7
  refine finishes_step 7 d rfl (by rip) (by exact mode) ((ends_mov64 _ _).2 ?_)
  refine finishes_step 10 ret_near rfl (by rip) (by exact mode) ((ends_ret ?_ ?_ ?_ ?_).2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact shadow
  · exact ⟨f.1, f.2⟩
  · exact (congrArg (Reachable r) back).mpr c5
  have atEnd := congrArg (· + 2#64 + 4#64) back
  refine finishes_step 5 jmp_4 rfl (by exact back) (by exact mode) ((ends_jmp ?_ ?_).2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · refine (congrArg (Reachable r) atEnd).mpr ?_
    rw [BitVec.add_assoc, BitVec.add_assoc]; exact c11
  rw [← gprs] at done
  exact finishes_end (by exact atEnd.trans (by rip)) (done _)

theorem start_call : callCopy.assume start default := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem callCopy_equivalent : callCopy.Equivalent := by
  refine ⟨⟨start, default, start_usual, start_call⟩, ?_⟩
  intro cpu r m u h
  refine finishes_call mov_rax_rdi (by decide) u h fun rip => ?_
  refine finishes_step 0 mov_rax_rdi rfl (by rip) (by exact u.in64BitMode) ((ends_mov64 _ _).2
    (finishes_end (by rip) ?_))
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ x => write_elsewhere x⟩

theorem callWrong_different : callWrong.Different := by
  refine ⟨plain.cpu, start, default, start_usual, start_call, ?_⟩
  refine finishes_call mov_rax_rsi (by decide) start_usual start_call fun rip => ?_
  refine finishes_step 0 mov_rax_rdi rfl (by rip) (by exact start_mode) ((ends_mov64 _ _).2
    (finishes_end (by rip) fun same => ?_))
  have rax : start.gpr.get .rsi = start.gpr.get .rdi := same.1 .rax (List.not_mem_nil)
  exact absurd rax (by decide +kernel)

/-- Code that has to run to its own end does not finish if it returns to an address outside.
Here the stack holds 5, and the code is the one byte at 0. -/
example : ¬ Runs (fun _ _ => True) plain.cpu [[0xC3]] start
    ((default : Contents).write ((bytesAt 0#64 8).place 5#64)) := by
  intro p
  cases p with
  | done e => exact absurd e (by decide +kernel)
  | step found d mode one rest =>
    cases found.symm.trans (show _ = some [0xC3] by decide +kernel)
    cases d.symm.trans ret_near
    have back : ((default : Contents).write ((bytesAt 0#64 8).place 5#64)).read 64
        (bytesAt ((next start [0xC3]).gpr.get .rsp) 8) = 5#64 := read_write 0#64 5#64
    have u : Usual (next start [0xC3]) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have q := (ends_ret u (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩
      (by rw [back]; decide +kernel)).1 one
    rw [back] at q
    cases rest _ _ q with
    | done e => exact absurd e (by decide +kernel)
    | step found => cases found.symm.trans (show _ = none by decide +kernel)

end MatchmarkX86.Examples

/-! Only Lean's three standard axioms -/

/--
info: 'MatchmarkX86.Examples.pushPop_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.pushPop_equivalent
/--
info: 'MatchmarkX86.Examples.pushPopSeen_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.pushPopSeen_different
/--
info: 'MatchmarkX86.Examples.callCopy_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.callCopy_equivalent
/--
info: 'MatchmarkX86.Examples.callWrong_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.callWrong_different
