/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Claim

/-! What aligned loads and stores do to memory. -/
namespace MatchmarkX86
open X86 X86.Insn

/-- The addresses of `size` bytes from `a` on -/
abbrev bytesAt (a : Bits 64) (size : Nat) : Loc := List.range' a.toNat size

/-- A load or store of `size` bytes at `a` that cannot fault and is not split -/
structure Fits (r : Regs) (a : Bits 64) (sz : Size) : Prop where
  canonical : Segmentation.canonicalRange r a sz.bytes = true
  aligned : a.toNat % sz.bytes = 0

theorem bytes_le (sz : Size) : sz.bytes ≤ 8 ∧ 8 * sz.bytes = sz.bits := by cases sz <;> decide

theorem inEight {a : Nat} {sz : Size} (h : a % sz.bytes = 0) : a % 8 + sz.bytes ≤ 8 := by
  cases sz <;> simp only [Size.bytes, Size.bits] at h ⊢ <;> omega

/-- The offset that an operand names -/
def offset (r : Regs) (a : Address) : Bits 64 :=
  Bits.zext 64 (Bits.zext a.width (a.origin.value r + a.disp))

variable {P : Loc × Regs → Contents → Prop} {r : Regs} {a : Address} {sz : Size} {m : Contents}
  {env : Sem.Env} {kind : AccessKind}

@[local simp] theorem prog_bind {α β : Type} (p : Prog α) (f : α → Prog β) : p >>= f = p.bind f := rfl
@[local simp] theorem prog_pure {α : Type} (a : α) : (pure a : Prog α) = .ret a := rfl
@[local simp] theorem sem_bind {α β : Type} (x : Sem α) (f : α → Sem β) :
    (x >>= f) env r = (x env r).bind fun y => f y.1 env y.2 := rfl
@[local simp] theorem sem_pure {α : Type} (a : α) : (pure a : Sem α) env r = .ret (a, r) := rfl

@[local simp] theorem prog_map {α β : Type} (f : α → β) (p : Prog α) :
    f <$> p = p.bind fun a => .ret (f a) := rfl
@[local simp] theorem sem_map {α β : Type} (f : α → β) (x : Sem α) :
    (f <$> x) env r = (x env r).bind fun y => .ret (f y.1, y.2) := rfl

/-- No check refuses the access, and no segment base is added. -/
theorem linear_eq (u : Usual r) (fs : a.seg ≠ .fs) (gs : a.seg ≠ .gs) {x : Bits 64}
    (f : Fits r x sz) :
    Sem.linearAddress a.seg x sz.bytes kind env r = .ret (x, r) := by
  have l : r.in64BitMode = true := by simp [Regs.in64BitMode, u.mode, Mode.is64Bit]
  have base : Segmentation.longModeBase r a.seg = 0#64 := by
    generalize a.seg = s at fs gs
    cases s <;> first | rfl | contradiction
  have start : Segmentation.start r a.seg x = x := by
    simp [Segmentation.start, l, base, Regs.addressWidth, Size32Up.wrap, Size32Up.size, Bits.zext]
  have linear : Segmentation.linear r a.seg x sz.bytes kind = .ret x := by
    simp [Segmentation.linear, u.mode, Segmentation.flat, u.tags, start, Segmentation.checked,
      f.canonical]
  have fs' : (a.seg == .fs) = false := by simpa using fs
  have gs' : (a.seg == .gs) = false := by simpa using gs
  cases kind <;> simp [Sem.linearAddress, Sem.regs, Sem.lift, Prog.bind, linear, fs', gs', Sem.whenShownIf,
    Sem.checkLass, Segmentation.lassViolation, u.lass, Sem.raiseIf, Sem.when, Sem.programAccess]

/-- The same with the check of alignment -/
theorem aligned_eq (u : Usual r) (fs : a.seg ≠ .fs) (gs : a.seg ≠ .gs) {x : Bits 64}
    (f : Fits r x sz) :
    Sem.linearAligned a.seg x sz.bytes kind env r = .ret (x, r) := by
  simp [Sem.linearAligned, Sem.attempt, Sem.detach, linear_eq u fs gs f, Prog.bind, Sem.lift,
    Prog.attempt, Sem.checkAlignment, Sem.regs, u.alignment, Sem.when]

theorem locate_eq {la : Bits 64} (h : la.toNat % sz.bytes = 0) (acc : Access) :
    Physical.locate la sz.bytes acc = Physical.locateInPage la sz.bytes acc := by
  have : sz.bytes ≤ 4096 - la.toNat % 4096 ∧ sz.bytes ≤ 64 - la.toNat % 64 := by
    have := inEight h; omega
  simp [Physical.locate, Physical.locateLines, pageBytes, lineBytes, Nat.min_eq_left this.1, this.2]

theorem split_eq {la : Bits 64} (h : la.toNat % sz.bytes = 0) (cpu : CpuModel) (s : Bool) :
    Physical.split cpu .ordinary s ⟨0, bytesAt la sz.bytes⟩ = .ret [⟨0, bytesAt la sz.bytes⟩] := by
  have first : (bytesAt la sz.bytes).headD 0 = la.toNat := by cases sz <;> rfl
  have whole : Physical.tearing cpu .ordinary la.toNat sz.bytes = none := by
    simp [Physical.tearing, Physical.within, inEight h]
  simp only [Physical.split, first, List.length_range', Physical.tears, whole]
  rfl

theorem zext_self (x : Bits 64) : Bits.zext 64 x = x := by simp [Bits.zext]

theorem wrap_eq (x : Bits 64) : Size32Up.b64.wrap x = x := by
  simp [Size32Up.wrap, Size32Up.size, Bits.zext]

/-- An operand is found at its own address. -/
theorem ends_locateMem (u : Usual r) (fs : a.seg ≠ .fs) (gs : a.seg ≠ .gs)
    (f : Fits r (offset r a) sz) :
    Ends P (locateMem a sz.bytes kind env r) m ↔ P (bytesAt (offset r a) sz.bytes, r) m := by
  have l : r.addressWidth = .b64 := by
    simp [Regs.addressWidth, Regs.in64BitMode, u.mode, Mode.is64Bit]
  have e : effectiveAddress a env r = .ret (offset r a, r) := rfl
  simp [locateMem, e, Sem.regs, Prog.bind, Sem.locate, aligned_eq u fs gs f, Sem.programAccess,
    Sem.lift, locate_eq f.aligned, Physical.locateInPage, Physical.translate, Prog.request, Ends, l,
    wrap_eq]

theorem read_eq {k n : Nat} (h : k = n) (loc : Loc) :
    Bits.zext n (m.read k loc) = m.read n loc := by
  subst h; simp [Bits.zext]

/-- A load gets what memory holds there. -/
theorem ends_readMem {P : Bits sz.bits × Regs → Contents → Prop} (u : Usual r) (fs : a.seg ≠ .fs)
    (gs : a.seg ≠ .gs) (f : Fits r (offset r a) sz) :
    Ends P (readMem sz a env r) m ↔
      P (m.read sz.bits (bytesAt (offset r a) sz.bytes), r) m := by
  have e := read_eq (m := m) (k := 8 * (bytesAt (offset r a) sz.bytes).length) (n := sz.bits)
    (by simp [(bytes_le sz).2]) (bytesAt (offset r a) sz.bytes)
  simp [readMem, Ends.bind, ends_locateMem u fs gs f, Sem.load, Sem.loadAs, Sem.cpu, Sem.lift,
    Prog.bind, Physical.load, split_eq f.aligned, Physical.loadPieces, Prog.mapM,
    Physical.loadPiece, Prog.request, Ends, e]

/-- A store changes just the bytes there. -/
theorem ends_writeMem {P : Unit × Regs → Contents → Prop} (u : Usual r) (fs : a.seg ≠ .fs)
    (gs : a.seg ≠ .gs) (f : Fits r (offset r a) sz) (v : Bits sz.bits) :
    Ends P (writeMem sz a v env r) m ↔
      P ((), r) (m.write ((bytesAt (offset r a) sz.bytes).place v)) := by
  have once (p : Piece) : Physical.mayRepeat sz.bits [p] = .ret [p] := by
    cases sz <;> rfl
  simp [writeMem, Ends.bind, ends_locateMem u fs gs f, Sem.store, Sem.storeAs, Sem.cpu, Sem.lift,
    Prog.bind, Physical.store, split_eq f.aligned, Physical.storePieces, Prog.forM, once,
    Physical.storePiece, Prog.request, Ends]

theorem write_held {bytes : Bytes} (h : ∀ x ∈ bytes, m.get x.1 = x.2) (b : PAddr) :
    (m.write bytes).get b = m.get b := by
  induction bytes generalizing m with
  | nil => rfl
  | cons x bytes ih =>
    have same (c : PAddr) : (m.set x.1 x.2).get c = m.get c := by
      rw [Table.get_set']; split
      · next e => rw [e, h x (.head _)]
      · rfl
    rw [Contents.write_cons, ih fun y hy => (same _).trans (h y (.tail _ hy)), same]

/-- Storing what was loaded from the same place changes nothing. -/
theorem write_read {n : Nat} {loc : Loc} (h : n = 8 * loc.length) (b : PAddr) :
    (m.write (loc.place (m.read n loc))).get b = m.get b :=
  write_held (Contents.holds_iff.1 ((Contents.holds_place h).2 rfl)) b

end MatchmarkX86
