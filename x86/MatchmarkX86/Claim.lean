/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import X86

/-! What it means that two pieces of x86-64 code do the same. Both may
jump and loop, but they have to come to their end. No verdict rests on this file. -/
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

/-- The instruction that starts `k` bytes into the code. There is none at the end of the code or in
the middle of an instruction. -/
def find : Code → Nat → Option (List Byte)
  | [], _ => none
  | bytes :: rest, k =>
    if k = 0 then some bytes else if k < bytes.length then none else find rest (k - bytes.length)

def size (code : Code) : Nat := (code.map List.length).sum

/-- `Finishes cpu code start P r m`: from registers `r` and memory `m`, the code that lies at `start`
comes to its end after finitely many instructions, and `P` holds there, whatever the processor does
where the model leaves a result open. RIP says which instruction is next, so the code can jump and
loop. Traps, breakpoints and the check of branch targets are left out. The code is not read from
memory, so a store into it goes unnoticed. -/
inductive Finishes (cpu : CpuModel) (code : Code) (start : Bits 64) (P : Regs → Contents → Prop) :
    Regs → Contents → Prop
  | done {r : Regs} {m : Contents} (atEnd : (r.rip - start).toNat = size code) (h : P r m) :
    Finishes cpu code start P r m
  /-- `Q` holds after the instruction, and from there the code finishes. Outside 64-bit mode the bytes
  can mean something else. -/
  | step {r : Regs} {m : Contents} {bytes : List Byte} {i : Instr}
    {Q : Unit × Regs → Contents → Prop} (found : find code (r.rip - start).toNat = some bytes)
    (decoded : decode bytes = some i) (mode : r.in64BitMode = true)
    (one : Ends Q (i.dispatch ⟨cpu, r⟩ (next r bytes)) m)
    (rest : ∀ x m, Q x m → Finishes cpu code start P x.2 m) : Finishes cpu code start P r m

/-- The code, which is where RIP points, finishes with `P`. -/
abbrev Runs (P : Regs → Contents → Prop) (cpu : CpuModel) (code : Code) (r : Regs) (m : Contents) :
    Prop := Finishes cpu code r.rip P r m

/-- 64-bit mode as programs usually find it: no check of alignment, and no address tags or LASS. -/
structure Usual (r : Regs) : Prop where
  mode : r.mode = .long64
  alignment : Sem.checksAlignment r = false
  tags : r.ignoresTags = false
  lass : r.cr4.lass = false

theorem Usual.in64BitMode {r : Regs} (u : Usual r) : r.in64BitMode = true := by
  simp [Regs.in64BitMode, u.mode, Mode.is64Bit]

theorem Usual.at {r : Regs} (u : Usual r) (rip : Bits 64) : Usual { r with rip := rip } :=
  ⟨u.1, u.2, u.3, u.4⟩

structure Claim where
  left : Code
  right : Code
  /-- What holds of the registers at the start. -/
  assume : Regs → Prop := fun _ => True
  /-- General registers that may differ at the end. All others have to agree. -/
  mayDiffer : List Gpr := []
  /-- Flags that have to agree at the end. -/
  flags : List Flag := []
  /-- Bytes of memory that may differ at the end, named by the registers at the start. -/
  scratch : Regs → PAddr → Prop := fun _ _ => False

/-- Memory and all registers agree, but for RIP and what the claim lets differ. `r` is the registers at
the start. -/
def Claim.Agree (c : Claim) (r a b : Regs) (ma mb : Contents) : Prop :=
  (∀ g, g ∉ c.mayDiffer → a.gpr.get g = b.gpr.get g) ∧
    (∀ f ∈ c.flags, a.flags.get f = b.flags.get f) ∧
    a.flags.df = b.flags.df ∧
    { a with rip := b.rip, gpr := b.gpr, flags := b.flags } = b ∧
    ∀ x, ¬ c.scratch r x → ma.get x = mb.get x

/-- `P` holds of the ends of both sides, whatever each does where the model leaves a result open. -/
def Claim.Both (c : Claim) (P : Regs → Regs → Contents → Contents → Prop) (cpu : CpuModel)
    (r : Regs) (m : Contents) : Prop :=
  Runs (fun a ma => Runs (fun b mb => P a b ma mb) cpu c.right r m) cpu c.left r m

/-- There is an input, and from each one both sides end and agree, on every processor. -/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ r, Usual r ∧ c.assume r
  sameResult : ∀ cpu r m, Usual r → c.assume r → c.Both (c.Agree r) cpu r m

/-- From some input both sides end and never agree. -/
def Claim.Different (c : Claim) : Prop :=
  ∃ cpu r m, Usual r ∧ c.assume r ∧ c.Both (fun a b ma mb => ¬ c.Agree r a b ma mb) cpu r m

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
variable {P Q : Regs → Contents → Prop} {cpu : CpuModel} {code : Code} {start : Bits 64}
  {r : Regs} {m : Contents}

/-- RIP is `k` bytes into the code. -/
theorem offset_of {k : Nat} (here : r.rip = start + Bits.ofNat 64 k) (small : k < 2 ^ 64) :
    (r.rip - start).toNat = k := by
  rw [here, BitVec.add_comm, BitVec.add_sub_cancel]
  exact Nat.mod_eq_of_lt small

/-- Carry out the instruction that is `k` bytes into the code. -/
theorem finishes_step {bytes : List Byte} {i : Instr} (k : Nat) (d : decode bytes = some i)
    (found : find code k = some bytes) (here : r.rip = start + Bits.ofNat 64 k)
    (mode : r.in64BitMode = true)
    (one : Ends (fun x m => Finishes cpu code start P x.2 m) (i.dispatch ⟨cpu, r⟩ (next r bytes)) m)
    (small : k < 2 ^ 64 := by decide) : Finishes cpu code start P r m :=
  .step (by rw [offset_of here small]; exact found) d mode one fun _ _ h => h

theorem finishes_end (here : r.rip = start + Bits.ofNat 64 (size code)) (h : P r m)
    (small : size code < 2 ^ 64 := by first | decide | simp [size]) : Finishes cpu code start P r m :=
  .done (offset_of here small) h

theorem find_lt {code : Code} {k : Nat} {bytes : List Byte} (h : find code k = some bytes) :
    k + bytes.length ≤ size code := by
  induction code generalizing k with
  | nil => cases h
  | cons b code ih =>
    have total : size (b :: code) = b.length + size code := by simp [size]
    rw [find] at h
    split at h
    · cases h; omega
    · split at h
      · cases h
      · have := ih h; omega

/-- No instruction starts at the end. -/
theorem not_at_end {bytes : List Byte} {i : Instr} (found : find code (size code) = some bytes)
    (d : decode bytes = some i) : False := by
  have := find_lt found
  have empty : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
  have none : decode [] = none := by decide +kernel
  rw [empty, none] at d
  cases d

theorem Finishes.and (p : Finishes cpu code start P r m) (q : Finishes cpu code start Q r m) :
    Finishes cpu code start (fun r m => P r m ∧ Q r m) r m := by
  induction p with
  | done e h =>
    cases q with
    | done _ h' => exact .done e ⟨h, h'⟩
    | step found d => exact (not_at_end (e ▸ found) d).elim
  | step found d mode one _ ih =>
    cases q with
    | done e => exact (not_at_end (e ▸ found) d).elim
    | step found' d' _ one' rest' =>
      cases found.symm.trans found'
      cases d.symm.trans d'
      exact .step found d mode (one.and one') fun x m h => ih x m h.1 (rest' x m h.2)

theorem Finishes.mono (h : ∀ r m, P r m → Q r m) (p : Finishes cpu code start P r m) :
    Finishes cpu code start Q r m := by
  induction p with
  | done e x => exact .done e (h _ _ x)
  | step found d mode one _ ih => exact .step found d mode one ih

theorem Finishes.not_false : ¬ Finishes cpu code start (fun _ _ => False) r m := by
  intro p
  induction p with
  | done _ h => exact h
  | step _ _ _ one _ ih => exact Ends.not_false (one.mono ih)
end

/-- No claim is both. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨cpu, r, m, hr, ha, hd⟩
  exact Finishes.not_false (((h.sameResult cpu r m hr ha).and hd).mono fun _ _ x =>
    Finishes.not_false ((x.1.and x.2).mono fun _ _ y => y.2 y.1))

end MatchmarkX86
