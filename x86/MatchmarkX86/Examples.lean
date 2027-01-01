/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Jump

/-! Seven small claims with their proofs. -/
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

/-- The code may jump 11 bytes ahead. -/
def room (r : Regs) : Prop := Reachable r (r.rip + 11#64)

/-- `mov rax, rdi; cmp rdi, rsi; je end; mov rax, rsi; end:` against `cmp rdi, rsi; mov rax, rsi`.
The copy is skipped only if both are equal. -/
def needlessIf : Claim where
  left := [[0x48, 0x89, 0xF8], [0x48, 0x39, 0xF7], [0x74, 3], [0x48, 0x89, 0xF0]]
  right := [[0x48, 0x39, 0xF7], [0x48, 0x89, 0xF0]]
  assume := room
  flags := [.cf, .pf, .af, .zf, .sf, .of]

/-- The same with `jne`. It skips the copy if they are not equal. -/
def wrongIf : Claim :=
  { needlessIf with left := [[0x48, 0x89, 0xF8], [0x48, 0x39, 0xF7], [0x75, 3], [0x48, 0x89, 0xF0]] }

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

theorem cmp_rdi_rsi : decode [0x48, 0x39, 0xF7] = some (.arithmetic
    (.cmp .b64 (.reg (.low .rdi) (.reg (.low .rsi))))) := by decide +kernel
theorem je_3 : decode [0x74, 3] = some (.branch (.jcc .equal .b64 3#64)) := by decide +kernel
theorem jne_3 : decode [0x75, 3] = some (.branch (.jcc .notEqual .b64 3#64)) := by decide +kernel

/-- `lzcnt rax, rdi` is `bsr rax, rdi` on a processor without LZCNT, so it is refused. -/
example : decode [0xF3, 0x48, 0x0F, 0xBD, 0xC7] = none := by decide +kernel
/-- So is `tzcnt rax, rdi`, which is `bsf rax, rdi` without BMI1. -/
example : decode [0xF3, 0x48, 0x0F, 0xBC, 0xC7] = none := by decide +kernel

/-- Each instruction ends the delay of interrupts that the one before it has asked for. -/
example (cpu : CpuModel) (r : Regs) (u : Usual r) (m : Contents) :
    Ends (fun a _ => a.interruptShadow = .none) (run cpu [[0xB8, 0, 0, 0, 0]] r) m := by
  have mode := u.in64BitMode
  refine (ends_run mov_eax_0 rfl (by exact mode)).2 ((ends_end rfl).2 ?_)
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

/-- Registers in 64-bit mode, with the carry flag set, 1 in RAX, 2 in RSI and 0 in RDI -/
def start : Regs :=
  let r : Regs := default
  { r with
    cr0 := .ofBits 0x80000011#64
    efer := { r.efer with lme := true, lma := true }
    gpr := (r.gpr.set .rax 1#64).set .rsi 2#64
    cs := .flatCode64 (.ofBits 0x33#16) 3#2
    flags := { r.flags with cf := true } }

theorem start_usual : Usual start :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem start_mode : start.in64BitMode = true := start_usual.in64BitMode

theorem start_aligned : aligned start := ⟨by decide +kernel, by decide +kernel⟩

theorem sum_equivalent : sum.Equivalent := by
  refine ⟨⟨start, start_usual, trivial⟩, ?_⟩
  intro cpu r m u _
  have mode := u.in64BitMode
  refine (ends_run mov_rax_rdi rfl (by exact mode)).2
    ((ends_run add_rax_rsi rfl (by exact mode)).2 ((ends_end rfl).2 ?_))
  refine (ends_run mov_rax_rsi rfl (by exact mode)).2
    ((ends_run add_rax_rdi rfl (by exact mode)).2 ((ends_end rfl).2 ?_))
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
  intro cpu r m u _
  have mode := u.in64BitMode
  refine (ends_run xor_eax_eax rfl (by exact mode)).2 ?_
  intro free
  cases free
  case false =>
    refine (ends_end (cpu := cpu) rfl).2
      ((ends_run mov_eax_0 rfl (by exact mode)).2 ((ends_end (cpu := cpu) rfl).2 ?_))
    refine And.intro ?_ ⟨fun _ h => (List.not_mem_nil h).elim, rfl, rfl, fun _ => rfl⟩
    intro g _
    cases g <;> first | rfl | exact zeroed (Bits.zext 32 (r.gpr.get .rax))
  case true =>
    intro n _
    refine (ends_end (cpu := cpu) rfl).2
      ((ends_run mov_eax_0 rfl (by exact mode)).2 ((ends_end (cpu := cpu) rfl).2 ?_))
    refine And.intro ?_ ⟨fun _ h => (List.not_mem_nil h).elim, rfl, rfl, fun _ => rfl⟩
    intro g _
    cases g <;> first | rfl | exact zeroed (Bits.zext 32 (r.gpr.get .rax))

theorem zeroCarry_different : zeroCarry.Different := by
  refine ⟨plain.cpu, start, default, start_usual, trivial, ?_⟩
  refine (ends_run xor_eax_eax rfl (by exact start_mode)).2 ?_
  intro free
  cases free
  · refine (ends_end (cpu := plain.cpu) rfl).2
      ((ends_run mov_eax_0 rfl (by exact start_mode)).2 ((ends_end (cpu := plain.cpu) rfl).2 ?_))
    intro h
    exact Bool.false_ne_true (h.2.1 .cf (.head _))
  · intro n _
    refine (ends_end (cpu := plain.cpu) rfl).2
      ((ends_run mov_eax_0 rfl (by exact start_mode)).2 ((ends_end (cpu := plain.cpu) rfl).2 ?_))
    intro h
    exact Bool.false_ne_true (h.2.1 .cf (.head _))

theorem offset_atRdi (r : Regs) : offset r atRdi = r.gpr.get .rdi := by
  simp [offset, atRdi, Address.inReg, AddrOrigin.value, Address.width, Bits.zext, Size16Up.bits]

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
  have mode := u.in64BitMode
  have u1 := usual_next u [0x48, 0x8B, 0x07]
  have h1 := aligned_next h [0x48, 0x8B, 0x07]
  refine (ends_run load_rax rfl (by exact mode)).2 ((ends_load_rax u1 h1).2 ?_)
  refine (ends_run store_rax rfl (by exact mode)).2 ((ends_store_rax (usual_next (usual_rax u1 _) _)
    (aligned_next (aligned_rax h1 _) _)).2 ((ends_end rfl).2 ?_))
  refine (ends_run load_rax rfl (by exact mode)).2 ((ends_load_rax u1 h1).2 ((ends_end rfl).2 ?_))
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, write_read rfl⟩

theorem storeLost_different : storeLost.Different := by
  refine ⟨plain.cpu, start, default, start_usual, start_aligned, ?_⟩
  refine (ends_run store_rax rfl (by exact start_mode)).2
    ((ends_store_rax (usual_next start_usual _)
    (aligned_next start_aligned _)).2 ((ends_end rfl).2 ((ends_end rfl).2 ?_)))
  intro h
  exact absurd (h.2.2.2.2 0) (by decide +kernel)

theorem ends_mov64 {P : Unit × Regs → Contents → Prop} {env : Sem.Env} {r : Regs} {m : Contents}
    (a b : Gpr) : Ends P ((mov64 a b).dispatch env r) m ↔
      P ((), { r with gpr := r.gpr.set a (r.gpr.get b) }) m := by
  change P ((), { r with gpr := r.gpr.set a (Bits.zext 64 (Bits.zext 64 (r.gpr.get b))) }) m ↔ _
  rw [zext_self, zext_self]

theorem ends_cmp {P : Unit × Regs → Contents → Prop} {env : Sem.Env} {r : Regs} {m : Contents} :
    Ends P ((Instr.arithmetic (.cmp .b64 (.reg (.low .rdi) (.reg (.low .rsi))))).dispatch env r) m ↔
      P ((), { r with flags := compareFlags (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags }) m := by
  change P ((), { r with
    flags := compareFlags (Bits.zext 64 (r.gpr.get .rdi)) (Bits.zext 64 (r.gpr.get .rsi)) r.flags }) m ↔ _
  rw [zext_self, zext_self]

theorem compare_equal {a b : Bits 64} {f : Flags} : (compareFlags a b f).zf = true ↔ a = b := by
  have h : (compareFlags a b f).zf = true ↔ a - b = 0#64 := by simp [subFlags, resultFlags]
  rw [h]
  exact ⟨fun e => by rw [← BitVec.sub_add_cancel a b, e, BitVec.zero_add], fun e => e ▸ BitVec.sub_self a⟩

/-- RIP is behind the jump and its target is 3 bytes further. -/
theorem ahead (a : Bits 64) : a + 3#64 ≠ a := by
  intro h
  have := congrArg (· - a) h
  simp [BitVec.add_comm a, BitVec.add_sub_cancel] at this

theorem target_eq (a : Bits 64) : a + 3#64 + 3#64 + 2#64 + 3#64 = a + 11#64 := by
  simp only [BitVec.add_assoc]; rfl

/-- The left side of `needlessIf` and `wrongIf`: RAX gets RDI if the jump is taken and RSI if not. -/
theorem ends_if {P : Regs → Contents → Prop} {cpu : CpuModel} {r : Regs} {m : Contents}
    {cond : Cond} {jump : List Byte} (size : jump.length = 2)
    (d : decode jump = some (.branch (.jcc cond .b64 3#64))) (u : Usual r) (h : room r)
    (taken : cond.holds (compareFlags (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags) = true →
      ∀ rip, P { next r [] with
        rip := rip
        gpr := r.gpr.set .rax (r.gpr.get .rdi)
        flags := compareFlags (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags } m)
    (passed : cond.holds (compareFlags (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags) = false →
      ∀ rip, P { next r [] with
        rip := rip
        gpr := (r.gpr.set .rax (r.gpr.get .rdi)).set .rax (r.gpr.get .rsi)
        flags := compareFlags (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags } m) :
    Ends P (run cpu [[0x48, 0x89, 0xF8], [0x48, 0x39, 0xF7], jump, [0x48, 0x89, 0xF0]] r) m := by
  have mode := u.in64BitMode
  refine (ends_run mov_rax_rdi rfl (by exact mode)).2 ((ends_mov64 _ _).2 ?_)
  refine (ends_run cmp_rdi_rsi rfl (by exact mode)).2 (ends_cmp.2 ?_)
  refine (ends_run d rfl (by exact mode)).2 ((ends_jcc ?_ ?_).2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4⟩
  · dsimp only
    rw [size]
    change Segmentation.canonicalRange r (r.rip + 3#64 + 3#64 + 2#64 + 3#64) 1 = true
    rw [target_eq]; exact h
  · dsimp only
    split
    · next c =>
      refine (ends_skip ?_).2 ((ends_end rfl).2 (taken c _))
      dsimp only
      rw [size]; exact ahead _
    · next c =>
      refine (ends_run mov_rax_rsi rfl (by exact mode)).2 ((ends_mov64 _ _).2 ((ends_end rfl).2 ?_))
      exact passed (Bool.eq_false_iff.2 c) _

theorem needlessIf_equivalent : needlessIf.Equivalent := by
  refine ⟨⟨start, start_usual, by unfold needlessIf room; decide +kernel⟩, ?_⟩
  intro cpu r m u h
  have mode := u.in64BitMode
  refine ends_if rfl je_3 u h (fun c rip => ?_) (fun c rip => ?_) <;>
    refine (ends_run cmp_rdi_rsi rfl (by exact mode)).2 (ends_cmp.2
      ((ends_run mov_rax_rsi rfl (by exact mode)).2
      ((ends_mov64 _ _).2
        ((ends_end rfl).2 ⟨fun g _ => ?_, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩))))
  · cases g <;> first | rfl | exact compare_equal.1 c
  · cases g <;> rfl

theorem jmp_back : decode [0xEB, 0xFE] = some (.branch (.jmp .b64 (-2#64))) := by decide +kernel
theorem jmp_1 : decode [0xEB, 1] = some (.branch (.jmp .b64 1#64)) := by decide +kernel

/-- Outside 64-bit mode the bytes can mean something else, so the run does not go on. -/
example {cpu : CpuModel} {r : Regs} {m : Contents} (mode : r.in64BitMode = false) :
    ¬ Ends (fun _ _ => True) (run cpu [[0x48, 0x89, 0xC0]] r) m := by
  simp [run, runFrom, mode, Ends]

/-- A jump to itself has no end. -/
example : ¬ Ends (fun _ _ => True) (run plain.cpu [[0xEB, 0xFE]] start) default := by
  intro h
  have h := (ends_jmp (usual_next start_usual _) (by decide +kernel)).1
    ((ends_run jmp_back rfl (by exact start_mode)).1 h)
  dsimp only at h
  rw [runFrom, ite_eq_right (by decide +kernel)] at h
  exact h

/-- Neither has a jump into the middle of an instruction. -/
example : ¬ Ends (fun _ _ => True) (run plain.cpu [[0xEB, 1], [0x48, 0x89, 0xF0]] start) default := by
  intro h
  have h := (ends_jmp (usual_next start_usual _) (by decide +kernel)).1
    ((ends_run jmp_1 rfl (by exact start_mode)).1 h)
  have h := (ends_skip (by decide +kernel)).1 h
  dsimp only at h
  rw [runFrom, ite_eq_right (by decide +kernel)] at h
  exact h

theorem wrongIf_different : wrongIf.Different := by
  have h : room start := by unfold room; decide +kernel
  refine ⟨plain.cpu, start, default, start_usual, h, ?_⟩
  refine ends_if rfl jne_3 start_usual h (fun _ rip => ?_) (fun c _ => absurd c (by decide +kernel))
  refine (ends_run cmp_rdi_rsi rfl (by exact start_mode)).2 (ends_cmp.2
    ((ends_run mov_rax_rsi rfl (by exact start_mode)).2
    ((ends_mov64 _ _).2 ((ends_end rfl).2 fun same => ?_))))
  have rax : start.gpr.get .rdi = start.gpr.get .rsi := same.1 .rax (List.not_mem_nil)
  exact absurd rax (by decide +kernel)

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
/--
info: 'MatchmarkX86.Examples.needlessIf_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.needlessIf_equivalent
/--
info: 'MatchmarkX86.Examples.wrongIf_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.wrongIf_different
