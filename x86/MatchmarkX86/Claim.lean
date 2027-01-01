/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import X86

/-! What it means that two pieces of x86-64 code do the same. A jump
may lead to a later instruction or to the end. A run in which one leads back or elsewhere does not
end, and no verdict follows from it. No verdict rests on this file. -/
namespace MatchmarkX86
open X86

/-- `p` started with memory `m` ends with `P`, whatever the processor does where the model leaves a
result open. Every address leads to the byte of the same number, no access faults, and nobody else
changes memory meanwhile. False if `p` raises a fault itself, leaves the model, or asks for
anything but ordinary loads and stores and the request of every jump to fetch its target anew. -/
def Ends {α : Type} (P : α → Contents → Prop) : Prog α → Contents → Prop
  | .ret a, m => P a m
  | .ask (.any bound) k, m => ∀ n : Nat, n ≤ bound → Ends P (k n) m
  | .ask (.choice _) k, m => ∀ b : Bool, Ends P (k b) m
  | .ask (.translate la _) k, m => Ends P (k (.ok la.toNat)) m
  | .ask (.load loc) k, m => Ends P (k (m.read _ loc)) m
  | .ask (.store .plain bytes) k, m => Ends P (k ()) (m.write bytes)
  | .ask (.fence .discardRewritten) k, m => Ends P (k ()) m
  | _, _ => False

/-- The bytes of each instruction. -/
abbrev Code := List (List Byte)

/-- A processor in 64-bit mode without optional features -/
abbrev plain : Decode.Dialect := Encode.baseline .long64 []

/-- The instruction that exactly these bytes encode on every processor in 64-bit mode. Bytes that
mean something else on a processor with more features have none: those of LZCNT are BSR on an old
processor. -/
def decode (bytes : List Byte) : Option Instr :=
  (decodeBytes plain bytes).filter fun i => (portableEncodings plain i).contains bytes

/-- Other processors read the bytes in the same way. -/
theorem decode_everywhere {bytes : List Byte} {i : Instr} (h : decode bytes = some i)
    {d : Decode.Dialect} (x : d.Extends plain) : decodeBytes d bytes = some i :=
  portableEncodingsDecode plain d i bytes x
    (List.contains_iff_mem.1 (Option.filter_eq_some_iff.1 h).2)

/-- The registers when an instruction of these bytes starts. RIP is already behind it, and two marks
left by the instruction before are gone. -/
abbrev next (r : Regs) (bytes : List Byte) : Regs :=
  { r with
    rip := r.rip + Bits.ofNat 64 bytes.length
    interruptShadow := .none
    systemFlags.rf := false }

/-- Carry out the instructions, the first of which is at `pc`. RIP says which one is next, and those
that a jump passes over are left out. An instruction that leads back, or to an address where none
of the rest starts, has no meaning here. So has one that stops half done, as a repeated one can,
and one that is reached outside 64-bit mode, where the bytes can mean something else. -/
def runFrom (cpu : CpuModel) (pc : Bits 64) : Code → Regs → Prog Regs
  | [], r => if r.rip = pc then .ret r else .exit (.stuck .instruction)
  | bytes :: rest, r =>
    if r.rip = pc then
      match r.in64BitMode, decode bytes with
      | false, _ | true, none => .exit (.stuck .instruction)
      | true, some i => (i.dispatch ⟨cpu, r⟩ (next r bytes)).bind fun x =>
          runFrom cpu (pc + Bits.ofNat 64 bytes.length) rest x.2
    else runFrom cpu (pc + Bits.ofNat 64 bytes.length) rest r

/-- Carry out the code, which is where RIP points. Traps, breakpoints and the check of branch
targets are left out. The code is not read from memory, so a store into it goes unnoticed. -/
def run (cpu : CpuModel) (code : Code) (r : Regs) : Prog Regs := runFrom cpu r.rip code r

/-- 64-bit mode as programs usually find it: no check of alignment, and no address tags or LASS. -/
structure Usual (r : Regs) : Prop where
  mode : r.mode = .long64
  alignment : Sem.checksAlignment r = false
  tags : r.ignoresTags = false
  lass : r.cr4.lass = false

theorem Usual.in64BitMode {r : Regs} (u : Usual r) : r.in64BitMode = true := by
  simp [Regs.in64BitMode, u.mode, Mode.is64Bit]

structure Claim where
  left : Code
  right : Code
  /-- What holds of the registers at the start. -/
  assume : Regs → Prop := fun _ => True
  /-- General registers that may differ at the end. All others have to agree. -/
  mayDiffer : List Gpr := []
  /-- Flags that have to agree at the end. -/
  flags : List Flag := []

/-- Memory and all registers agree, but for RIP and what the claim lets differ. -/
def Claim.Agree (c : Claim) (a b : Regs) (ma mb : Contents) : Prop :=
  (∀ g, g ∉ c.mayDiffer → a.gpr.get g = b.gpr.get g) ∧
    (∀ f ∈ c.flags, a.flags.get f = b.flags.get f) ∧
    a.flags.df = b.flags.df ∧
    { a with rip := b.rip, gpr := b.gpr, flags := b.flags } = b ∧
    ∀ x, ma.get x = mb.get x

/-- `P` holds of the ends of both sides, whatever each does where the model leaves a result open. -/
def Claim.Both (c : Claim) (P : Regs → Regs → Contents → Contents → Prop) (cpu : CpuModel)
    (r : Regs) (m : Contents) : Prop :=
  Ends (fun a ma => Ends (fun b mb => P a b ma mb) (run cpu c.right r) m) (run cpu c.left r) m

/-- There is an input, and from each one both sides end and agree, on every processor. -/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ r, Usual r ∧ c.assume r
  sameResult : ∀ cpu r m, Usual r → c.assume r → c.Both c.Agree cpu r m

/-- From some input both sides end and never agree. -/
def Claim.Different (c : Claim) : Prop :=
  ∃ cpu r m, Usual r ∧ c.assume r ∧ c.Both (fun a b ma mb => ¬ c.Agree a b ma mb) cpu r m

section
variable {α β : Type} {P Q : α → Contents → Prop}

theorem Ends.not_false {p : Prog α} {m : Contents} : ¬ Ends (fun _ _ => False) p m := by
  fun_induction Ends (fun _ _ => False) p m with
  | case1 => exact id
  | case2 m bound k ih => exact fun h => ih 0 (h 0 (Nat.zero_le _))
  | case3 m d k ih => exact fun h => ih true (h true)
  | case4 _ _ _ _ ih => exact ih
  | case5 _ _ _ ih => exact ih
  | case6 _ _ _ ih => exact ih
  | case7 _ _ ih => exact ih
  | case8 => exact id

theorem Ends.mono {p : Prog α} {m : Contents} (h : ∀ a m, P a m → Q a m) :
    Ends P p m → Ends Q p m := by
  fun_induction Ends P p m with
  | case1 => exact h _ _
  | case2 m bound k ih => exact fun x n l => ih n (x n l)
  | case3 m d k ih => exact fun x b => ih b (x b)
  | case4 _ _ _ _ ih => exact ih
  | case5 _ _ _ ih => exact ih
  | case6 _ _ _ ih => exact ih
  | case7 _ _ ih => exact ih
  | case8 => exact False.elim

theorem Ends.and {p : Prog α} {m : Contents} :
    Ends P p m → Ends Q p m → Ends (fun a m => P a m ∧ Q a m) p m := by
  fun_induction Ends P p m with
  | case1 => exact And.intro
  | case2 m bound k ih => exact fun x y n l => ih n (x n l) (y n l)
  | case3 m d k ih => exact fun x y b => ih b (x b) (y b)
  | case4 _ _ _ _ ih => exact ih
  | case5 _ _ _ ih => exact ih
  | case6 _ _ _ ih => exact ih
  | case7 _ _ ih => exact ih
  | case8 => exact fun x _ => x.elim

/-- One computation after another -/
theorem Ends.bind {P : β → Contents → Prop} {p : Prog α} {f : α → Prog β} {m : Contents} :
    Ends P (p.bind f) m ↔ Ends (fun a m => Ends P (f a) m) p m := by
  fun_induction Ends (fun a m => Ends P (f a) m) p m with
  | case1 => exact Iff.rfl
  | case2 m bound k ih => exact forall_congr' fun n => forall_congr' fun _ => ih n
  | case3 m d k ih => exact forall_congr' ih
  | case4 _ _ _ _ ih => exact ih
  | case5 _ _ _ ih => exact ih
  | case6 _ _ _ ih => exact ih
  | case7 _ _ ih => exact ih
  | case8 p m h1 h2 h3 h4 h5 h6 h7 =>
    rcases p with a | x | ⟨q, k⟩
    · exact (h1 _ rfl).elim
    · exact Iff.rfl
    · cases q with
      | any => exact (h2 _ _ rfl).elim
      | choice => exact (h3 _ _ rfl).elim
      | translate => exact (h4 _ _ _ rfl).elim
      | load => exact (h5 _ _ rfl).elim
      | store kind => cases kind <;> first | exact (h6 _ _ rfl).elim | exact Iff.rfl
      | fence f => cases f <;> first | exact (h7 _ rfl).elim | exact Iff.rfl
      | _ => exact Iff.rfl
end

section
variable {P : Regs → Contents → Prop} {cpu : CpuModel} {pc : Bits 64} {bytes : List Byte}
  {rest : Code} {r : Regs} {m : Contents}

/-- One step of `run` -/
theorem ends_run {i : Instr} (h : decode bytes = some i) (here : r.rip = pc)
    (mode : r.in64BitMode = true) :
    Ends P (runFrom cpu pc (bytes :: rest) r) m ↔
      Ends (fun x m => Ends P (runFrom cpu (pc + Bits.ofNat 64 bytes.length) rest x.2) m)
        (i.dispatch ⟨cpu, r⟩ (next r bytes)) m := by
  simp only [runFrom, h, mode, ite_eq_left here, Ends.bind]

/-- An instruction that a jump passes over -/
theorem ends_skip (passed : r.rip ≠ pc) :
    Ends P (runFrom cpu pc (bytes :: rest) r) m ↔
      Ends P (runFrom cpu (pc + Bits.ofNat 64 bytes.length) rest r) m := by
  simp only [runFrom, ite_eq_right passed]

theorem ends_end (here : r.rip = pc) : Ends P (runFrom cpu pc [] r) m ↔ P r m := by
  simp only [runFrom, ite_eq_left here, Ends]
end

/-- No claim is both. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨cpu, r, m, hr, ha, hd⟩
  exact Ends.not_false (((h.sameResult cpu r m hr ha).and hd).mono fun _ _ x =>
    Ends.not_false ((x.1.and x.2).mono fun _ _ y => y.2 y.1))

end MatchmarkX86
