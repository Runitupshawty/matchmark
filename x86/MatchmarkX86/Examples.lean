/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Memory

/-! Five small claims with their proofs. -/
namespace MatchmarkX86.Examples
open X86 X86.Insn

/-- `mov rax, rdi; add rax, rsi` against `mov rax, rsi; add rax, rdi`, with every
flag -/
def sum : Claim where
  left := [[0x48, 0x89, 0xF8], [0x48, 0x01, 0xF0]]
  right := [[0x48, 0x89, 0xF0], [0x48, 0x01, 0xF8]]
  flags := [.cf, .pf, .af, .zf, .sf, .of]

/-- `xor eax, eax` against `mov eax, 0` -/
def zero : Claim where
  left := [[0x31, 0xC0]]
  right := [[0xB8, 0, 0, 0, 0]]

/-- The same, where the carry flag matters. `xor` clears it and `mov` leaves it alone. -/
def zeroCarry : Claim := { zero with flags := [.cf] }

/-- RDI holds a canonical address that is a multiple of 8. -/
def aligned (r : Regs) : Prop := Fits r (r.gpr.get .rdi) .b64

/-- `mov rax, [rdi]; mov [rdi], rax` against `mov rax, [rdi]` -/
def storeBack : Claim where
  left := [[0x48, 0x8B, 0x07], [0x48, 0x89, 0x07]]
  right := [[0x48, 0x8B, 0x07]]
  assume := aligned
  flags := [.cf, .pf, .af, .zf, .sf, .of]

/-- `mov [rdi], rax` against nothing. Only memory differs. -/
def storeLost : Claim where
  left := [[0x48, 0x89, 0x07]]
  right := []
  assume := aligned

def mov64 (a b : Gpr) : Instr := .move (.mov .b64 (.reg (.low a) (.reg (.low b))))
def add64 (a b : Gpr) : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low a) (.reg (.low b)))) .set)

theorem mov_rax_rdi : decode [0x48, 0x89, 0xF8] = some (mov64 .rax .rdi) := by decide +kernel
theorem add_rax_rsi : decode [0x48, 0x01, 0xF0] = some (add64 .rax .rsi) := by decide +kernel
theorem mov_rax_rsi : decode [0x48, 0x89, 0xF0] = some (mov64 .rax .rsi) := by decide +kernel
theorem add_rax_rdi : decode [0x48, 0x01, 0xF8] = some (add64 .rax .rdi) := by decide +kernel
theorem xor_eax_eax : decode [0x31, 0xC0] = some (.arithmetic
    (.alu .xor .b32 (.inPlace (.reg (.low .rax) (.reg (.low .rax)))) .set)) := by decide +kernel
theorem mov_eax_0 : decode [0xB8, 0, 0, 0, 0] =
    some (.move (.mov .b32 (.reg (.low .rax) (.imm 0#32)))) := by decide +kernel

def atRdi : Address := .inReg .ds .rdi .b64

theorem load_rax : decode [0x48, 0x8B, 0x07] =
    some (.move (.mov .b64 (.reg (.low .rax) (.mem atRdi)))) := by decide +kernel
theorem store_rax : decode [0x48, 0x89, 0x07] =
    some (.move (.mov .b64 (.mem atRdi (.reg (.low .rax))))) := by decide +kernel

/-- `lzcnt rax, rdi` is `bsr rax, rdi` on a processor without LZCNT, so it is refused. -/
example : decode [0xF3, 0x48, 0x0F, 0xBD, 0xC7] = none := by decide +kernel
/-- So is `tzcnt rax, rdi`, which is `bsf rax, rdi` without BMI1. -/
example : decode [0xF3, 0x48, 0x0F, 0xBC, 0xC7] = none := by decide +kernel

/-- Each instruction ends the delay of interrupts that the one before it has asked for. -/
example (cpu : CpuModel) (r : Regs) (m : Contents) :
    Ends (fun a _ => a.interruptShadow = .none) (run cpu [[0xB8, 0, 0, 0, 0]] r) m := by
  refine (ends_run mov_eax_0).2 (And.intro rfl ?_)
  exact rfl

theorem addFlags_comm {n : Nat} (a b : Bits n) (f : Flags) :
    addFlags a b (a + b) f = addFlags b a (b + a) f := by
  have h : b + a = a + b := BitVec.add_comm b a
  have and : b &&& a = a &&& b := BitVec.and_comm b a
  have or : b ||| a = a ||| b := BitVec.or_comm b a
  have xor : b ^^^ a = a ^^^ b := BitVec.xor_comm b a
  have over : (b ^^^ (a + b)) &&& (a ^^^ (a + b)) = (a ^^^ (a + b)) &&& (b ^^^ (a + b)) :=
    BitVec.and_comm _ _
  simp only [addFlags, h, and, or, xor, over]

/-- Registers in 64-bit mode, with the carry flag set, 1 in RAX and 0 in RDI -/
def start : Regs :=
  let r : Regs := default
  { r with
    cr0 := .ofBits 0x80000011#64
    efer := { r.efer with lme := true, lma := true }
    gpr := r.gpr.set .rax 1#64
    cs := .flatCode64 (.ofBits 0x33#16) 3#2
    flags := { r.flags with cf := true } }

theorem start_usual : Usual start :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem start_aligned : aligned start := ⟨by decide +kernel, by decide +kernel⟩

theorem sum_equivalent : sum.Equivalent := by
  refine ⟨⟨start, start_usual, trivial⟩, ?_⟩
  intro cpu r m _ _
  refine (ends_run mov_rax_rdi).2 (And.intro rfl ((ends_run add_rax_rsi).2 (And.intro rfl ?_)))
  refine (ends_run mov_rax_rsi).2 (And.intro rfl ((ends_run add_rax_rdi).2 (And.intro rfl ?_)))
  refine And.intro ?_ ⟨?_, rfl, rfl, fun _ => rfl⟩
  · intro g _
    cases g <;> first | rfl | exact BitVec.add_comm _ _
  · intro f _
    exact congrArg (Flags.get · f) (addFlags_comm (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags)

theorem zeroed (x : Bits 32) : Bits.zext 64 (x ^^^ x) = Bits.zext 64 0#32 :=
  congrArg (Bits.zext 64) BitVec.xor_self

/-- The model lets the processor choose the auxiliary flag after `xor`, so each choice is a case. -/
theorem zero_equivalent : zero.Equivalent := by
  refine ⟨⟨start, start_usual, trivial⟩, ?_⟩
  intro cpu r m _ _
  refine (ends_run xor_eax_eax).2 ?_
  intro free
  cases free
  case false =>
    refine And.intro rfl ((ends_run mov_eax_0).2 (And.intro rfl ?_))
    refine And.intro ?_ ⟨fun _ h => (List.not_mem_nil h).elim, rfl, rfl, fun _ => rfl⟩
    intro g _
    cases g <;> first | rfl | exact zeroed (Bits.zext 32 (r.gpr.get .rax))
  case true =>
    intro n _
    refine And.intro rfl ((ends_run mov_eax_0).2 (And.intro rfl ?_))
    refine And.intro ?_ ⟨fun _ h => (List.not_mem_nil h).elim, rfl, rfl, fun _ => rfl⟩
    intro g _
    cases g <;> first | rfl | exact zeroed (Bits.zext 32 (r.gpr.get .rax))

theorem zeroCarry_different : zeroCarry.Different := by
  refine ⟨plain.cpu, start, default, start_usual, trivial, ?_⟩
  refine (ends_run xor_eax_eax).2 ?_
  intro free
  cases free
  · refine And.intro rfl ((ends_run mov_eax_0).2 (And.intro rfl ?_))
    intro h
    exact Bool.false_ne_true (h.2.1 .cf (.head _))
  · intro n _
    refine And.intro rfl ((ends_run mov_eax_0).2 (And.intro rfl ?_))
    intro h
    exact Bool.false_ne_true (h.2.1 .cf (.head _))

theorem offset_atRdi (r : Regs) : offset r atRdi = r.gpr.get .rdi := by
  simp [offset, atRdi, Address.inReg, AddrOrigin.value, Address.width, Bits.zext, Size16Up.bits]

theorem zext_self (x : Bits 64) : Bits.zext 64 x = x := by simp [Bits.zext]

theorem load_eq : (Instr.move (.mov .b64 (.reg (.low .rax) (.mem atRdi)))).dispatch =
    readMem .b64 atRdi >>= writeGpr .b64 .rax := rfl

theorem store_eq : (Instr.move (.mov .b64 (.mem atRdi (.reg (.low .rax))))).dispatch =
    readGpr .b64 .rax >>= writeMem .b64 atRdi := rfl

theorem write_rax (v : Bits 64) (env : Sem.Env) (r : Regs) : writeGpr .b64 .rax v env r =
    .ret ((), { r with gpr := r.gpr.set .rax (Bits.zext 64 v) }) := rfl

theorem read_rax (env : Sem.Env) (r : Regs) :
    readGpr .b64 .rax env r = .ret (Bits.zext 64 (r.gpr.get .rax), r) := rfl

theorem bind_apply {α β : Type} (x : Sem α) (f : α → Sem β) (env : Sem.Env) (r : Regs) :
    (x >>= f) env r = (x env r).bind fun y => f y.1 env y.2 := rfl

theorem fits_atRdi {r : Regs} (h : aligned r) : Fits r (offset r atRdi) .b64 :=
  offset_atRdi r ▸ h

theorem ends_load_rax {P : Unit × Regs → Contents → Prop} {env : Sem.Env} {r : Regs} {m : Contents}
    (u : Usual r) (h : aligned r) :
    Ends P ((Instr.move (.mov .b64 (.reg (.low .rax) (.mem atRdi)))).dispatch env r) m ↔
      P ((), { r with gpr := r.gpr.set .rax (m.read 64 (bytesAt (r.gpr.get .rdi) 8)) }) m := by
  rw [load_eq, bind_apply, Ends.bind, ends_readMem u (by decide) (by decide) (fits_atRdi h),
    offset_atRdi, write_rax, zext_self, Ends]
  rfl

theorem ends_store_rax {P : Unit × Regs → Contents → Prop} {env : Sem.Env} {r : Regs}
    {m : Contents} (u : Usual r) (h : aligned r) :
    Ends P ((Instr.move (.mov .b64 (.mem atRdi (.reg (.low .rax))))).dispatch env r) m ↔
      P ((), r) (m.write ((bytesAt (r.gpr.get .rdi) 8).place (r.gpr.get .rax))) := by
  rw [store_eq, bind_apply, read_rax, Prog.bind,
    ends_writeMem u (by decide) (by decide) (fits_atRdi h), offset_atRdi, zext_self]
  rfl

/-- What the start of an instruction changes does not matter to the conditions. -/
theorem usual_next {r : Regs} (u : Usual r) (bytes : List Byte) : Usual (next r bytes) :=
  ⟨u.1, u.2, u.3, u.4⟩

theorem aligned_next {r : Regs} (h : aligned r) (bytes : List Byte) : aligned (next r bytes) :=
  ⟨h.1, h.2⟩

/-- Nor does RAX. -/
theorem usual_rax {r : Regs} (u : Usual r) (v : Bits 64) :
    Usual { r with gpr := r.gpr.set .rax v } := ⟨u.1, u.2, u.3, u.4⟩

theorem aligned_rax {r : Regs} (h : aligned r) (v : Bits 64) :
    aligned { r with gpr := r.gpr.set .rax v } := by
  have same : (r.gpr.set .rax v).get .rdi = r.gpr.get .rdi := rfl
  unfold aligned
  simp only [same]
  exact ⟨h.1, h.2⟩

theorem storeBack_equivalent : storeBack.Equivalent := by
  refine ⟨⟨start, start_usual, start_aligned⟩, ?_⟩
  intro cpu r m u h
  have u1 := usual_next u [0x48, 0x8B, 0x07]
  have h1 := aligned_next h [0x48, 0x8B, 0x07]
  refine (ends_run load_rax).2 ((ends_load_rax u1 h1).2 ⟨rfl, ?_⟩)
  refine (ends_run store_rax).2 ((ends_store_rax (usual_next (usual_rax u1 _) _)
    (aligned_next (aligned_rax h1 _) _)).2 ⟨rfl, ?_⟩)
  refine (ends_run load_rax).2 ((ends_load_rax u1 h1).2 ⟨rfl, ?_⟩)
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, write_read rfl⟩

theorem storeLost_different : storeLost.Different := by
  refine ⟨plain.cpu, start, default, start_usual, start_aligned, ?_⟩
  refine (ends_run store_rax).2 ((ends_store_rax (usual_next start_usual _)
    (aligned_next start_aligned _)).2 ⟨rfl, ?_⟩)
  intro h
  exact absurd (h.2.2.2.2 0) (by decide +kernel)

end MatchmarkX86.Examples

/-! Only Lean's three standard axioms -/

/--
info: 'MatchmarkX86.Examples.sum_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.sum_equivalent
/--
info: 'MatchmarkX86.Examples.zero_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.zero_equivalent
/--
info: 'MatchmarkX86.Examples.zeroCarry_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.zeroCarry_different
/--
info: 'MatchmarkX86.Examples.storeBack_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.storeBack_equivalent
/--
info: 'MatchmarkX86.Examples.storeLost_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.storeLost_different
/--
info: 'MatchmarkX86.decode_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.decode_everywhere
