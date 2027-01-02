/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.StackExamples

/-! Claims about whole functions, which end with their own `ret`. -/
namespace MatchmarkX86.Examples
open X86 X86.Insn

/-- RSP holds a multiple of 8, and the 24 bytes below it and the 8 bytes from it on have canonical
addresses. The function is called from outside its `size` bytes, a jump back does not fault, and the
shadow stack is off. -/
structure Called (size : Nat) (r : Regs) (m : Contents) : Prop where
  first : Fits r (r.gpr.get .rsp - 8#64) .b64
  second : Fits r (r.gpr.get .rsp - 16#64) .b64
  third : Fits r (r.gpr.get .rsp - 24#64) .b64
  top : Fits r (r.gpr.get .rsp) .b64
  shadow : r.shadowActive = false
  back : Reachable r (returnAddress r m)
  outside : calledFromOutside size r m

/-- `long add(long a, long b) { return a + b; }` as GCC 13.3 compiles it with
`-fcf-protection=none`, with `-O0` against `-O2`. The left side keeps both numbers on the stack and uses RDX. -/
def add : Claim where
  left := [
    [0x55],                   -- push rbp
    [0x48, 0x89, 0xE5],       -- mov rbp, rsp
    [0x48, 0x89, 0x7D, 0xF8], -- mov [rbp-8], rdi
    [0x48, 0x89, 0x75, 0xF0], -- mov [rbp-16], rsi
    [0x48, 0x8B, 0x55, 0xF8], -- mov rdx, [rbp-8]
    [0x48, 0x8B, 0x45, 0xF0], -- mov rax, [rbp-16]
    [0x48, 0x01, 0xD0],       -- add rax, rdx
    [0x5D],                   -- pop rbp
    [0xC3]]                   -- ret
  right := [
    [0x48, 0x8D, 0x04, 0x37], -- lea rax, [rdi+rsi]
    [0xC3]]                   -- ret
  returns := true
  assume := Called 25
  mayDiffer := [.rdx]
  scratch r a := a ∈ bytesAt (r.gpr.get .rsp - 8#64) 8 ∨ a ∈ bytesAt (r.gpr.get .rsp - 16#64) 8 ∨
    a ∈ bytesAt (r.gpr.get .rsp - 24#64) 8

/-- The same, where the right side adds one more: `lea rax, [rdi+rsi+1]` -/
def addWrong : Claim := { add with right := [[0x48, 0x8D, 0x44, 0x37, 1], [0xC3]] }

/-- A load of 8 bytes does not see a store of 8 bytes in another place. -/
theorem read_elsewhere {m : Contents} {a b v : Bits 64} (ha : a.toNat % 8 = 0)
    (hb : b.toNat % 8 = 0) (other : a ≠ b) :
    (m.write ((bytesAt a 8).place v)).read 64 (bytesAt b 8) = m.read 64 (bytesAt b 8) := by
  have : a.toNat ≠ b.toNat := fun e => other (BitVec.eq_of_toNat_eq e)
  refine Contents.read_congr 64 fun x hx => write_elsewhere fun hy => ?_
  rw [List.mem_range'_1] at hx hy
  omega

/-- The place `delta` bytes from RBP, as an operand -/
abbrev fromRbp (delta : Bits 64) : Address := ⟨.ss, .regs (some .rbp) none, delta, .b64⟩

theorem offset_fromRbp (r : Regs) (delta : Bits 64) :
    offset r (fromRbp delta) = r.gpr.get .rbp + delta := by
  simp [offset, AddrOrigin.value, Address.width, Bits.zext, Size16Up.bits]

section
variable {P : Unit × Regs → Contents → Prop} {env : Sem.Env} {r : Regs} {m : Contents}
  {a v delta : Bits 64}

/-- `mov [rbp+delta], g` stores `v` to the address `a`. -/
theorem ends_store (u : Usual r) (g : Gpr) (here : r.gpr.get .rbp + delta = a)
    (f : Fits r a .b64) (held : r.gpr.get g = v)
    (h : P ((), r) (m.write ((bytesAt a 8).place v))) :
    Ends P ((Instr.move (.mov .b64 (.mem (fromRbp delta) (.reg (.low g))))).dispatch env r) m := by
  rw [← offset_fromRbp] at here
  subst here held
  change Ends P (writeMem .b64 (fromRbp delta) (Bits.zext 64 (r.gpr.get g)) env r) m
  rw [ends_writeMem u (by simp) (by simp) f, zext_self]
  exact h

/-- `mov g, [rbp+delta]` loads `v` from the address `a`. -/
theorem ends_load (u : Usual r) (g : Gpr) (here : r.gpr.get .rbp + delta = a)
    (f : Fits r a .b64) (held : m.read 64 (bytesAt a 8) = v)
    (h : P ((), { r with gpr := r.gpr.set g v }) m) :
    Ends P ((Instr.move (.mov .b64 (.reg (.low g) (.mem (fromRbp delta))))).dispatch env r) m := by
  rw [← offset_fromRbp] at here
  subst here held
  change Ends P ((readMem .b64 (fromRbp delta) env r).bind fun x =>
    .ret ((), { x.2 with gpr := x.2.gpr.set g (Bits.zext 64 x.1) })) m
  rw [Ends.bind, ends_readMem u (by simp) (by simp) f, zext_self]
  exact h

/-- `pop g` loads `v` from the address `a` and moves RSP to `top`. -/
theorem ends_pop_to {top : Bits 64} (u : Usual r) (g : Gpr) (rsp : r.gpr.get .rsp = a)
    (f : Fits r a .b64) (held : m.read 64 (bytesAt a 8) = v) (above : a + 8#64 = top)
    (h : P ((), { r with gpr := (r.gpr.set .rsp top).set g v }) m) :
    Ends P ((Instr.stack (.pop .b64 (.reg (.low g)))).dispatch env r) m := by
  subst rsp held above
  exact (ends_pop u g f).2 h

/-- `add a, b` -/
theorem ends_add64 (a b : Gpr) : Ends P ((add64 a b).dispatch env r) m ↔
    P ((), { r with
      gpr := r.gpr.set a (r.gpr.get a + r.gpr.get b)
      flags := addFlags (r.gpr.get a) (r.gpr.get b) (r.gpr.get a + r.gpr.get b) r.flags }) m := by
  change P ((), { r with
    gpr := r.gpr.set a (Bits.zext 64 (Bits.zext 64 (r.gpr.get a) + Bits.zext 64 (r.gpr.get b)))
    flags := addFlags (Bits.zext 64 (r.gpr.get a)) (Bits.zext 64 (r.gpr.get b))
      (Bits.zext 64 (r.gpr.get a) + Bits.zext 64 (r.gpr.get b)) r.flags }) m ↔ _
  simp only [zext_self]

/-- `lea rax, [rdi+rsi+delta]` -/
abbrev leaSum (delta : Bits 64) : Instr :=
  .move (.lea .b64 .rax ⟨.ds, .regs (some .rdi) (some ⟨.rsi, .x1⟩), delta, .b64⟩)

theorem ends_lea (delta : Bits 64) : Ends P ((leaSum delta).dispatch env r) m ↔
    P ((), { r with gpr := r.gpr.set .rax (r.gpr.get .rdi + r.gpr.get .rsi + delta) }) m := by
  have e : offset r ⟨.ds, .regs (some .rdi) (some ⟨.rsi, .x1⟩), delta, .b64⟩ =
      r.gpr.get .rdi + r.gpr.get .rsi + delta := by
    simp [offset, AddrOrigin.value, Address.width, Bits.zext, Size16Up.bits, Scale.shift]
  rw [← e, ← zext_self (offset r _)]
  exact Iff.rfl
end

theorem push_rbp : decode [0x55] = some (.stack (.push .b64 (.reg (.low .rbp)))) := by
  decide +kernel
theorem mov_rbp_rsp : decode [0x48, 0x89, 0xE5] = some (mov64 .rbp .rsp) := by decide +kernel
theorem store_rdi : decode [0x48, 0x89, 0x7D, 0xF8] =
    some (.move (.mov .b64 (.mem (fromRbp (-8#64)) (.reg (.low .rdi))))) := by decide +kernel
theorem store_rsi : decode [0x48, 0x89, 0x75, 0xF0] =
    some (.move (.mov .b64 (.mem (fromRbp (-16#64)) (.reg (.low .rsi))))) := by decide +kernel
theorem load_rdx_rbp : decode [0x48, 0x8B, 0x55, 0xF8] =
    some (.move (.mov .b64 (.reg (.low .rdx) (.mem (fromRbp (-8#64)))))) := by decide +kernel
theorem load_rax_rbp : decode [0x48, 0x8B, 0x45, 0xF0] =
    some (.move (.mov .b64 (.reg (.low .rax) (.mem (fromRbp (-16#64)))))) := by decide +kernel
theorem add_rax_rdx : decode [0x48, 0x01, 0xD0] = some (add64 .rax .rdx) := by decide +kernel
theorem pop_rbp : decode [0x5D] = some (.stack (.pop .b64 (.reg (.low .rbp)))) := by
  decide +kernel
theorem lea_sum : decode [0x48, 0x8D, 0x04, 0x37] = some (leaSum 0#64) := by decide +kernel
theorem lea_sum_1 : decode [0x48, 0x8D, 0x44, 0x37, 1] = some (leaSum 1#64) := by decide +kernel

/-- The `ret` of a function that is `k` bytes into the code. RSP is `top` again, where the return
address still is. -/
theorem finishes_ret {P : Regs → Contents → Prop} {cpu : CpuModel} {code : Code}
    {begin stop top : Bits 64} {r : Regs} {m : Contents} (k : Nat) (u : Usual r)
    (found : find code k = some [0xC3]) (here : r.rip = begin + Bits.ofNat 64 k)
    (shadow : r.shadowActive = false) (rsp : r.gpr.get .rsp = top) (f : Fits r top .b64)
    (held : m.read 64 (bytesAt top 8) = stop) (back : Reachable r stop)
    (outside : size code ≤ (stop - begin).toNat)
    (h : P { next r [] with rip := stop, gpr := r.gpr.set .rsp (top + 8#64) } m)
    (small : k < 2 ^ 64 := by decide) : Finishes cpu code begin stop P r m := by
  subst rsp held
  exact finishes_step k ret_near found here u.in64BitMode
    ((ends_ret (usual_next u _) shadow ⟨f.1, f.2⟩ back).2 (.done rfl outside h)) small

/-- What the left side of `add` writes to the registers, in its order, and what is left at
the end -/
theorem add_gprs (g : Table Gpr (Bits 64)) (low top up x y sum : Bits 64) :
    (((((((g.set .rsp low).set .rbp low).set .rdx x).set .rax y).set .rax sum).set .rsp top).set
      .rbp (g.get .rbp)).set .rsp up = ((g.set .rdx x).set .rax sum).set .rsp up :=
  Table.ext _ _ fun k => by cases k <;> rfl

/-- The left side of `add` and `addWrong`: RAX gets the sum and RDX gets RDI. Memory changes only in
the 24 bytes below the stack pointer. -/
theorem finishes_add {P : Regs → Contents → Prop} {cpu : CpuModel} {r : Regs} {m : Contents}
    (u : Usual r) (h : Called 25 r m)
    (done : ∀ f mx, f.df = r.flags.df → (∀ a, ¬ add.scratch r a → mx.get a = m.get a) →
      P { next r [] with
        rip := returnAddress r m
        gpr := ((r.gpr.set .rdx (r.gpr.get .rdi)).set .rax (r.gpr.get .rsi + r.gpr.get .rdi)).set
          .rsp (r.gpr.get .rsp + 8#64)
        flags := f } mx) :
    Finishes cpu add.left r.rip (returnAddress r m) P r m := by
  obtain ⟨f1, f2, f3, f0, shadow, back, outside⟩ := h
  have mode := u.in64BitMode
  have far (x : Bits 64) : x - 8#64 ≠ x ∧ x - 16#64 ≠ x ∧ x - 24#64 ≠ x ∧ x - 16#64 ≠ x - 8#64 ∧
      x - 24#64 ≠ x - 8#64 ∧ x - 24#64 ≠ x - 16#64 := by
    simp only [ne_eq, BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have near (x : Bits 64) : x - 8#64 + -8#64 = x - 16#64 ∧ x - 8#64 + -16#64 = x - 24#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact ⟨rfl, rfl⟩
  obtain ⟨n10, n20, n30, n21, n31, n32⟩ := far (r.gpr.get .rsp)
  obtain ⟨near2, near3⟩ := near (r.gpr.get .rsp)
  -- What the four slots hold after the three stores
  let m1 := m.write ((bytesAt (r.gpr.get .rsp - 8#64) 8).place (r.gpr.get .rbp))
  let m2 := m1.write ((bytesAt (r.gpr.get .rsp - 16#64) 8).place (r.gpr.get .rdi))
  let m3 := m2.write ((bytesAt (r.gpr.get .rsp - 24#64) 8).place (r.gpr.get .rsi))
  have held3 : m3.read 64 (bytesAt (r.gpr.get .rsp - 24#64) 8) = r.gpr.get .rsi := read_write _ _
  have held2 : m3.read 64 (bytesAt (r.gpr.get .rsp - 16#64) 8) = r.gpr.get .rdi :=
    (read_elsewhere f3.2 f2.2 n32).trans (read_write _ _)
  have held1 : m3.read 64 (bytesAt (r.gpr.get .rsp - 8#64) 8) = r.gpr.get .rbp :=
    (read_elsewhere f3.2 f1.2 n31).trans ((read_elsewhere f2.2 f1.2 n21).trans (read_write _ _))
  have held0 : m3.read 64 (bytesAt (r.gpr.get .rsp) 8) = returnAddress r m :=
    (read_elsewhere f3.2 f0.2 n30).trans
      ((read_elsewhere f2.2 f0.2 n20).trans (read_elsewhere f1.2 f0.2 n10))
  refine finishes_step 0 push_rbp rfl (by rip) (by exact mode) ((ends_push ?_ .rbp ?_).2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f1.1, f1.2⟩
  refine finishes_step 1 mov_rbp_rsp rfl (by rip) (by exact mode) ((ends_mov64 _ _).2 ?_)
  refine finishes_step 4 store_rdi rfl (by rip) (by exact mode)
    (ends_store ?_ .rdi near2 ?_ rfl ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f2.1, f2.2⟩
  refine finishes_step 8 store_rsi rfl (by rip) (by exact mode)
    (ends_store ?_ .rsi near3 ?_ rfl ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f3.1, f3.2⟩
  refine finishes_step 12 load_rdx_rbp rfl (by rip) (by exact mode)
    (ends_load ?_ .rdx near2 ?_ held2 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f2.1, f2.2⟩
  refine finishes_step 16 load_rax_rbp rfl (by rip) (by exact mode)
    (ends_load ?_ .rax near3 ?_ held3 ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f3.1, f3.2⟩
  refine finishes_step 20 add_rax_rdx rfl (by rip) (by exact mode) ((ends_add64 _ _).2 ?_)
  refine finishes_step 23 pop_rbp rfl (by rip) (by exact mode)
    (ends_pop_to ?_ .rbp rfl ?_ held1 (BitVec.sub_add_cancel _ _) ?_)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f1.1, f1.2⟩
  refine finishes_ret 24 ?_ rfl (by rip) shadow rfl ?_ held0 back outside ?_
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f0.1, f0.2⟩
  have gprs := add_gprs r.gpr (r.gpr.get .rsp - 8#64) (r.gpr.get .rsp) (r.gpr.get .rsp + 8#64)
    (r.gpr.get .rdi) (r.gpr.get .rsi) (r.gpr.get .rsi + r.gpr.get .rdi)
  rw [← gprs] at done
  refine done _ m3 rfl fun a out => ?_
  exact (write_elsewhere fun x => out (.inr (.inr x))).trans
    ((write_elsewhere fun x => out (.inr (.inl x))).trans (write_elsewhere fun x => out (.inl x)))

/-- The right side of `add` and `addWrong`: RAX gets the sum and `delta`. -/
theorem finishes_lea {P : Regs → Contents → Prop} {cpu : CpuModel} {r : Regs} {m : Contents}
    {bytes : List Byte} {delta : Bits 64} (d : decode bytes = some (leaSum delta))
    (found : find [bytes, [0xC3]] bytes.length = some [0xC3]) (small : bytes.length < 24)
    (u : Usual r) (h : Called 25 r m)
    (done : P { next r [] with
      rip := returnAddress r m
      gpr := (r.gpr.set .rax (r.gpr.get .rdi + r.gpr.get .rsi + delta)).set .rsp
        (r.gpr.get .rsp + 8#64) } m) :
    Finishes cpu [bytes, [0xC3]] r.rip (returnAddress r m) P r m := by
  have fits : size [bytes, [0xC3]] ≤ 25 := by simp [size]; omega
  refine finishes_step 0 d rfl (by rip) u.in64BitMode ((ends_lea _).2 ?_)
  refine finishes_ret bytes.length ?_ found rfl h.shadow rfl ?_ rfl h.back
    (Nat.le_trans fits h.outside) done (by omega)
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨h.top.1, h.top.2⟩

/-- The code lies at 32, and the stack pointer and the return address are 0. -/
def called : Regs := { start with rip := 32#64 }

theorem called_usual : Usual called := start_usual.at _

/-- Memory is all zeros. -/
theorem called_called : Called 25 called default := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    (try unfold calledFromOutside) <;> decide +kernel

theorem add_equivalent : add.Equivalent := by
  refine ⟨⟨called, default, called_usual, called_called⟩, fun cpu r m u h => ?_⟩
  refine finishes_add u h fun f mx df same =>
    ⟨Table.get_set_self .., finishes_lea lea_sum rfl (by decide) u h ⟨Table.get_set_self .., ?_⟩⟩
  refine ⟨fun g other => ?_, fun _ x => (List.not_mem_nil x).elim, df, rfl, same⟩
  cases g <;> first
    | rfl
    | exact absurd (.head _) other
    | exact (BitVec.add_comm _ _).trans (BitVec.add_zero _).symm

theorem addWrong_different : addWrong.Different := by
  refine ⟨plain.cpu, called, default, called_usual, called_called, ?_⟩
  refine finishes_add called_usual called_called fun f mx _ _ => ⟨Table.get_set_self ..,
    finishes_lea lea_sum_1 rfl (by decide) called_usual called_called
      ⟨Table.get_set_self .., fun same => ?_⟩⟩
  have rax : called.gpr.get .rsi + called.gpr.get .rdi =
    called.gpr.get .rdi + called.gpr.get .rsi + 1#64 := same.1 .rax (by decide)
  exact absurd rax (by decide +kernel)

/-- `mov rax, rdi` without a `ret` does not return, even if its caller waits right behind it. -/
example {r : Regs} {m : Contents} :
    ¬ Returns (fun _ _ => True) plain.cpu [[0x48, 0x89, 0xF8]] r m := by
  intro p
  have q := (ends_mov64 _ _).1 (finishes_after 0 mov_rax_rdi rfl (by rip) p)
  cases q with
  | done _ _ h =>
    have same : r.gpr.get .rsp = r.gpr.get .rsp + 8#64 := h.1
    exact absurd (offset_of (k := 8) same (by decide)) (by rw [BitVec.sub_self]; decide)
  | step found d => exact not_outside found d (Nat.le_of_eq (offset_of rfl (by decide)).symm)

/-- `pop rax; push rdi; ret` puts RDI in the place of its return address, so it goes to RDI and not
back to its caller. -/
example {r : Regs} {m : Contents} (u : Usual r) (shadow : r.shadowActive = false)
    (f : Fits r (r.gpr.get .rsp) .b64) (c : Reachable r (r.gpr.get .rdi))
    (outside : 3 ≤ (r.gpr.get .rdi - r.rip).toNat) (other : r.gpr.get .rdi ≠ returnAddress r m) :
    ¬ Returns (fun _ _ => True) plain.cpu [[0x58], [0x57], [0xC3]] r m := by
  intro p
  have top : r.gpr.get .rsp + 8#64 - 8#64 = r.gpr.get .rsp := BitVec.add_sub_cancel _ _
  have f' : Fits r (r.gpr.get .rsp + 8#64 - 8#64) .b64 := top.symm ▸ f
  have back : (m.write ((bytesAt (r.gpr.get .rsp + 8#64 - 8#64) 8).place (r.gpr.get .rdi))).read 64
      (bytesAt (r.gpr.get .rsp + 8#64 - 8#64) 8) = r.gpr.get .rdi := read_write _ _
  have q := finishes_after 0 pop_rax rfl (by rip) p
  rw [ends_pop (usual_next u _) .rax ⟨f.1, f.2⟩] at q
  have q := finishes_after 1 push_rdi rfl (by rip) q
  rw [ends_push] at q
  · have q := finishes_after 2 ret_near rfl (by rip) q
    rw [ends_ret] at q
    · exact other (finishes_at q back outside)
    · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
    · exact shadow
    · exact ⟨f'.1, f'.2⟩
    · exact (congrArg (Reachable r) back).mpr c
  · exact ⟨u.1, u.2, u.3, u.4, rfl, rfl⟩
  · exact ⟨f'.1, f'.2⟩

/-- A lone `ret` at address 0 whose caller is there too: the return address lies in the code, so
this is no end. -/
example : ¬ Returns (fun _ _ => True) plain.cpu [[0xC3]] start default :=
  fun p => absurd (finishes_outside p) (by decide +kernel)

/-- A lone `ret` goes back to its caller and takes the return address from the stack. -/
example {cpu : CpuModel} {r : Regs} {m : Contents} (u : Usual r) (shadow : r.shadowActive = false)
    (f : Fits r (r.gpr.get .rsp) .b64) (c : Reachable r (returnAddress r m))
    (outside : calledFromOutside 1 r m) :
    Returns (fun a ma => a.gpr = r.gpr.set .rsp (r.gpr.get .rsp + 8#64) ∧ ma = m) cpu [[0xC3]]
      r m :=
  finishes_step 0 ret_near rfl (by rip) (by exact u.in64BitMode)
    ((ends_ret (usual_next u _) shadow ⟨f.1, f.2⟩ c).2 (.done rfl outside ⟨Table.get_set_self .., rfl, rfl⟩))

end MatchmarkX86.Examples

/-! Only Lean's three standard axioms -/

/--
info: 'MatchmarkX86.Examples.add_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.add_equivalent
/--
info: 'MatchmarkX86.Examples.addWrong_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.addWrong_different
