/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls

/-!
# A check that shows `Different` for code with calls

`different_of_check` turns one evaluation into a proof of `Claim.Different`. The check follows both sides of a claim
from one stack and one state, with `Side.follow`. At each call of a function that is only named it makes up what the
function answers from an `Answer`, the same on both sides, and checks that the call counts and that the made-up
answer fits the description. A difference in the functions that are called, in what a called function reads, or at the
end ends the check.

Each condition that the definitions put on all addresses is checked for a few of them: the bytes of the stack, of the
parts of memory that the function may use, and of the parts that the called function gets. The code of a side can
change no other byte, and the made-up answers set every byte outside of the stack to the same number on both sides.
-/

set_option autoImplicit false

namespace Matchmark.Prove.CallRuns

open RV32 Calls

/-- What a named function answers at one call. The call decides which of these numbers go where. -/
structure Answer where
  /-- the value of each register that the function may change -/
  register : Reg → Word
  /-- a byte of memory outside of the stack, by its address, or of the stack, by its distance from the low end -/
  byte : Word → BitVec 8
  /-- a byte of a part in the stack that the function writes to, by the number of the part and the place in it -/
  part : Nat → Nat → BitVec 8

/--
A register after a call. The protected registers stay, unless the function returns something in them. All others
get the same number on both sides.
-/
def Answer.registerAfter (answer : Answer) (f : Function) (before : Regs) (i : Reg) : Word :=
  if i ∈ f.results ∨ i ∉ kept then answer.register i else before i

/--
A byte of memory after a call. `regs` are the registers at the call. Memory outside of the stack gets a number
for its address. The stack of the caller stays, except for parts that the function writes to: those get a number
for their place in the part, which is the same on both sides wherever the two stacks keep the part. Below the
stack pointer, and in parts that are only `scratch`, the number goes with the place in the stack, so it is the
same on both sides at the same address.
-/
def Answer.byteAfter (answer : Answer) (f : Function) (S : Stack) (regs : Regs) (address : Word)
    (before : BitVec 8) : BitVec 8 :=
  let relative := address - .ofNat 32 S.low
  if ¬ S.Has address then answer.byte address
  else if S.Free regs address then answer.byte relative
  else
    let parts := f.memory.zipIdx.filter fun (p, _) => decide ((p.region regs).Has address 1)
    if parts.all (·.1.use == .read) then before
    else match parts.find? (·.1.use != .scratch) with
      | some (p, j) => answer.part j (address - (p.region regs).base).toNat
      | none => answer.byte relative

/-- The state after a call in the state `s`, on the stack `S` -/
def Answer.after (answer : Answer) (f : Function) (S : Stack) (s : State) : State :=
  ⟨fun i => answer.registerAfter f s.regs i, fun a => answer.byteAfter f S s.regs a (s.mem a)⟩

theorem Answer.byteAfter_outside (answer : Answer) (f : Function) {S : Stack} (regs : Regs) {a : Word}
    (before : BitVec 8) (h : ¬ S.Has a) : answer.byteAfter f S regs a before = answer.byte a := by
  simp [Answer.byteAfter, h]

/-- Answers with finitely many numbers that are not zero, as a proof names them -/
structure Reply where
  registers : List (Reg × Word) := []
  bytes : List (Word × BitVec 8) := []
  parts : List ((Nat × Nat) × BitVec 8) := []
  deriving DecidableEq, Repr, Inhabited

def Reply.answer (r : Reply) : Answer where
  register i := (r.registers.lookup i).getD 0#32
  byte a := (r.bytes.lookup a).getD 0#8
  part j n := (r.parts.lookup (j, n)).getD 0#8

end Matchmark.Prove.CallRuns

namespace Matchmark.Prove.CallCheck

open RV32 Calls CallRuns

/-! ## Lists of addresses and registers -/

/-- The addresses of a stack, the lowest first -/
def addresses (S : Stack) : List Word := (List.range (S.high - S.low)).map fun k => .ofNat 32 (S.low + k)

theorem mem_addresses {S : Stack} {a : Word} (h : S.Has a) : a ∈ addresses S := by
  refine List.mem_map.2 ⟨a.toNat - S.low, List.mem_range.2 (by have := h.2; have := h.1; omega), ?_⟩
  rw [Nat.add_sub_cancel' h.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The addresses of a part of memory -/
def bytes (g : Region) : List Word := (List.range g.size).map fun n => g.base + .ofNat 32 n

theorem mem_bytes {g : Region} {a : Word} (h : g.Has a 1) : a ∈ bytes g := by
  obtain ⟨n, hn, rfl⟩ := byte_of_has h
  exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩

def allRegs : List Reg := (List.range 32).map (BitVec.ofNat 5)

theorem mem_allRegs (i : Reg) : i ∈ allRegs :=
  List.mem_map.2 ⟨i.toNat, List.mem_range.2 i.isLt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-- Each byte of the parts, with its address on the left and on the right -/
def pairs (parts : List Calls.Memory) (r q : Regs) : List (Word × Word) :=
  parts.flatMap fun p => (List.range p.size).map fun n => ((p.region r).base + .ofNat 32 n, (p.region q).base + .ofNat 32 n)

theorem mem_pairs {parts : List Calls.Memory} {r q : Regs} {p : Calls.Memory} (hp : p ∈ parts) {n : Nat}
    (hn : n < p.size) : ((p.region r).base + .ofNat 32 n, (p.region q).base + .ofNat 32 n) ∈ pairs parts r q :=
  List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩⟩

/-- The bytes of the memory that the code of the compared function may use -/
def regionBytes (c : Calls.Claim) (s₀ : State) : List Word := (c.function.regions s₀.regs).flatMap bytes

/-!
## Faster runs in compiled code

Registers are functions, so compiled code works out a register again at each look at it, and looks at the registers
before that each time. The time doubles and more with each instruction and each call. The versions here work out all
registers once after each instruction. Only compiled code takes them: proofs see the definitions as they are.
-/

/-- The same state, with each register worked out once -/
def settled (s : State) : State :=
  let values := (allRegs.map s.regs).toArray
  ⟨fun i => values.getD i.toNat 0#32, s.mem⟩

theorem settled_eq (s : State) : settled s = s := by
  have regs : (settled s).regs = s.regs := funext fun i => by
    have small : i.toNat < 32 := i.isLt
    simp [settled, allRegs, small]
  exact congrArg (State.mk · s.mem) regs

def _root_.Matchmark.Calls.Side.followSettled (side : Side) : Nat → Point → Point
  | n + 1, .at pc back s => side.followSettled n (side.next pc back (settled s))
  | _, p => p

@[csimp] theorem _root_.Matchmark.Calls.Side.follow_eq_followSettled : @Side.follow = @Side.followSettled := by
  funext side n
  induction n with
  | zero => funext p; cases p <;> rfl
  | succ n ih =>
    funext p
    cases p with
    | «at» pc back s => simp only [Side.follow, Side.followSettled, settled_eq, ih]
    | _ => rfl

def _root_.Matchmark.Prove.CallRuns.Answer.afterSettled (answer : Answer) (f : Function) (S : Stack) (s : State) : State :=
  settled ⟨fun i => answer.registerAfter f s.regs i, fun a => answer.byteAfter f S s.regs a (s.mem a)⟩

@[csimp] theorem _root_.Matchmark.Prove.CallRuns.Answer.after_eq_afterSettled : @Answer.after = @Answer.afterSettled := by
  funext answer f S s
  exact (settled_eq _).symm

/-! ## The code of a side changes only the memory that it may use -/

theorem stores_inside {parts : List Region} {address : Word} {n : Nat} (small : n ≤ 4)
    (ok : allowed parts address n true = true) {a : Word} (out : ∀ g ∈ parts, g.writable = true → ¬ g.Has a 1) :
    ∀ k < n, a ≠ address + .ofNat 32 k := by
  intro k hk same
  obtain ⟨-, any⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨g, hg, has⟩ := List.any_eq_true.1 any
  obtain ⟨has, writes⟩ := Bool.and_eq_true_iff.1 has
  have has : (address - g.base).toNat + n ≤ g.size := of_decide_eq_true has
  refine out g hg (by simpa using writes) ?_
  subst same
  show (address + BitVec.ofNat 32 k - g.base).toNat + 1 ≤ g.size
  have k32 : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 32 k = x at k32
  subst k32
  bv_omega

theorem _root_.Matchmark.Calls.Side.goTo_state (side : Side) (pc : Word) (back : List Word) (s : State) :
    (side.goTo pc back s).state = s := by
  unfold Side.goTo
  split <;> rfl

theorem _root_.Matchmark.Calls.Side.comeBack_state (side : Side) (ra : Word) (back : List Word) (s : State) :
    side.comeBack ra back s = .stuck ∨ (side.comeBack ra back s).state = s := by
  cases back with
  | nil => exact .inr rfl
  | cons latest rest =>
    unfold Side.comeBack
    dsimp only
    split
    · exact .inr (Side.goTo_state ..)
    · exact .inl rfl

theorem _root_.Matchmark.Calls.Side.next_mem (side : Side) (pc : Word) (back : List Word) (s : State) {a : Word}
    (out : ∀ g ∈ side.memory, g.writable = true → ¬ g.Has a 1) :
    side.next pc back s = .stuck ∨ (side.next pc back s).state.mem a = s.mem a := by
  unfold Side.next
  cases fetch side.code pc with
  | none => exact .inl rfl
  | some i =>
    dsimp only
    cases callOffset i with
    | some offset => exact .inr (by rw [Side.goTo_state])
    | none =>
      cases decoded : i.decode with
      | none => left; simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]
      | some instr =>
        cases instr with
        | branch c x y offset => exact .inr (by dsimp only; rw [Side.goTo_state])
        | jump offset => exact .inr (by dsimp only; rw [Side.goTo_state])
        | ret =>
          dsimp only
          rcases Side.comeBack_state side (read s.regs 1#5) back s with h | h
          · exact .inl h
          · exact .inr (by rw [h])
        | reg op rd x y =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]
          exact .inr (by rw [Side.goTo_state])
        | imm op rd x value =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]
          exact .inr (by rw [Side.goTo_state])
        | lui rd value =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]
          exact .inr (by rw [Side.goTo_state])
        | load op rd x offset =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]
          cases allowed side.memory (RV32.read s.regs x + offset) op.size false with
          | true => exact .inr (by simp only [↓reduceIte, Side.goTo_state])
          | false => exact .inl rfl
        | store op x y offset =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]
          cases ok : allowed side.memory (RV32.read s.regs x + offset) op.size true with
          | true =>
            refine .inr ?_
            simp only [↓reduceIte, Side.goTo_state]
            exact write_other _ _ _ _ _ (stores_inside (by cases op <;> decide) ok out)
          | false => exact .inl rfl

/-- Between two calls, the code of a side changes no byte outside of the memory that it may use. -/
theorem _root_.Matchmark.Calls.Side.Stops.mem {side : Side} {p x : Point} (h : side.Stops p x) {a : Word}
    (out : ∀ g ∈ side.memory, g.writable = true → ¬ g.Has a 1) : x.state.mem a = p.state.mem a := by
  induction h with
  | call => rfl
  | exit => rfl
  | @next pc back s _ rest ih =>
    rcases Side.next_mem side pc back s out with stuck | same
    · rw [stuck] at rest
      cases rest
    · exact ih.trans same

/-! ## The checks -/

/-
Each check goes through lists of addresses and registers. Without these two instances, `decide` would go through all
the values of a register or an address instead.
-/
attribute [-instance] BitVec.instDecidableForallBitVec BitVec.instDecidableExistsBitVec
  BitVec.instDecidableForallBitVecSucc BitVec.instDecidableExistsBitVecSucc
  BitVec.instDecidableForallBitVecZero BitVec.instDecidableExistsBitVecZero

instance (e : Exit) : Decidable e.Aligned := inferInstanceAs (Decidable (_ = _))

instance (f : Function) (S : Stack) (r : Regs) (a : Word) : Decidable (f.Leftover S r a) := by
  unfold Function.Leftover
  infer_instance

/-- Both sides return, and differ in what counts. The address of a byte that differs is in this list. -/
def ExitCheck (c : Calls.Claim) (S : Stack) (s₀ : State) (a b : Exit) : Prop :=
  a.Aligned ∧ b.Aligned ∧ (a.target ≠ b.target ∨ (∃ i ∈ kept ++ c.function.results, read a.regs i ≠ read b.regs i) ∨
    ∃ address ∈ addresses S ++ regionBytes c s₀, a.mem address ≠ b.mem address ∧
      ((¬ S.Has address ∧ ∀ p ∈ c.function.memory, ¬ (p.region s₀.regs).Has address 1) ∨
        ∃ p ∈ c.function.memory, (p.region s₀.regs).Has address 1 ∧ p.use ≠ .scratch))

instance (c : Calls.Claim) (S : Stack) (s₀ : State) (a b : Exit) : Decidable (ExitCheck c S s₀ a b) := by
  unfold ExitCheck
  infer_instance

/-- Both sides call `f`, with a difference in what it reads for certain -/
def ArgsCheck (f : Function) (S : Stack) (s t : State) : Prop :=
  f.Ready S s.regs ∧ f.Ready S t.regs ∧ ((∃ i ∈ f.args, read s.regs i ≠ read t.regs i) ∨
    ∃ p ∈ f.memory, p.use ≠ .fill ∧ ∃ n ∈ List.range p.size,
      s.mem ((p.region s.regs).base + .ofNat 32 n) ≠ t.mem ((p.region t.regs).base + .ofNat 32 n))

instance (f : Function) (S : Stack) (s t : State) : Decidable (ArgsCheck f S s t) := by
  unfold ArgsCheck
  infer_instance

/-- `Function.Alike`, for the bytes that the code may have changed -/
def AlikeCheck (c : Calls.Claim) (s₀ : State) (f : Function) (S : Stack) (s t : State) : Prop :=
  f.Ready S s.regs ∧ f.Ready S t.regs ∧
  (∀ i ∈ f.args ++ f.mayRead ++ [3#5, 4#5], read s.regs i = read t.regs i) ∧
  (∀ a ∈ regionBytes c s₀, ¬ S.Has a → s.mem a = t.mem a) ∧
  (∀ x ∈ pairs (f.memory.filter (·.use ≠ .fill)) s.regs t.regs, s.mem x.1 = t.mem x.2) ∧
  (∀ x ∈ pairs f.memory s.regs t.regs, x.1 = x.2 ∨ (S.Has x.1 ∧ S.Has x.2)) ∧
  (∀ x ∈ pairs f.memory s.regs t.regs, ∀ y ∈ pairs f.memory s.regs t.regs, (x.1 = y.1 ↔ x.2 = y.2))

instance (c : Calls.Claim) (s₀ : State) (f : Function) (S : Stack) (s t : State) :
    Decidable (AlikeCheck c s₀ f S s t) := by
  unfold AlikeCheck
  infer_instance

/-- The answers `s'` and `t'` fit the description of `f`, and the two sides agree after them. -/
def AnswerCheck (f : Function) (S : Stack) (s t s' t' : State) : Prop :=
  (∀ i ∈ kept, i ∉ f.results → read s'.regs i = read s.regs i) ∧
  (∀ i ∈ kept, i ∉ f.results → read t'.regs i = read t.regs i) ∧
  (∀ a ∈ addresses S, ¬ S.Free s.regs a → (∀ p ∈ f.memory, (p.region s.regs).Has a 1 → p.use = .read) →
    s'.mem a = s.mem a) ∧
  (∀ a ∈ addresses S, ¬ S.Free t.regs a → (∀ p ∈ f.memory, (p.region t.regs).Has a 1 → p.use = .read) →
    t'.mem a = t.mem a) ∧
  (∀ i ∈ f.results, read s'.regs i = read t'.regs i) ∧
  (∀ x ∈ pairs (f.memory.filter (·.use ≠ .scratch)) s.regs t.regs, s'.mem x.1 = t'.mem x.2) ∧
  (∀ i ∈ allRegs, i ∉ kept → read s'.regs i = read t'.regs i) ∧
  (∀ a ∈ addresses S ++ f.memory.flatMap (fun p => bytes (p.region s.regs)),
    f.Leftover S s.regs a → f.Leftover S t.regs a → s'.mem a = t'.mem a)

set_option synthInstance.maxSize 512 in
instance (f : Function) (S : Stack) (s t s' t' : State) : Decidable (AnswerCheck f S s t s' t') := by
  unfold AnswerCheck
  infer_instance

/-- A call that counts, an answer `s'` and `t'` that fits the description of `f`, and no difference after it -/
def LaterCheck (c : Calls.Claim) (s₀ : State) (f : Function) (S : Stack) (s t s' t' : State) : Prop :=
  AlikeCheck c s₀ f S s t ∧ f.returns = true ∧ AnswerCheck f S s t s' t'

instance (c : Calls.Claim) (s₀ : State) (f : Function) (S : Stack) (s t s' t' : State) :
    Decidable (LaterCheck c s₀ f S s t s' t') := by
  unfold LaterCheck
  infer_instance

/-- The two points differ at once: in what they call, in what a call reads, or at the end. -/
def final (c : Calls.Claim) (S : Stack) (s₀ : State) : Point → Point → Bool
  | .exit a, .exit b => decide (ExitCheck c S s₀ a b)
  | .call f _ s, .exit b => decide (f.Ready S s.regs ∧ b.Aligned)
  | .exit a, .call g _ t => decide (a.Aligned ∧ g.Ready S t.regs)
  | .call f _ s, .call g _ t =>
    decide (f ≠ g ∧ f.Ready S s.regs ∧ g.Ready S t.regs) || decide (f = g ∧ ArgsCheck f S s t)
  | _, _ => false

/--
Follows both sides to the next call or the end, with at most `n` instructions on each side, and finds a difference
there or after the call. The answers are for the calls, the first one first.
-/
def check (c : Calls.Claim) (S : Stack) (s₀ : State) (n : Nat) : List Answer → Point → Point → Bool
  | [], p, q => final c S s₀ ((c.leftSide s₀.regs).follow n p) ((c.rightSide s₀.regs).follow n q)
  | answer :: rest, p, q =>
    final c S s₀ ((c.leftSide s₀.regs).follow n p) ((c.rightSide s₀.regs).follow n q) ||
      match (c.leftSide s₀.regs).follow n p, (c.rightSide s₀.regs).follow n q with
      | .call f back s, .call g back' t =>
        decide (f = g ∧ LaterCheck c s₀ f S s t (answer.after f S s) (answer.after f S t)) &&
          check c S s₀ n rest ((c.leftSide s₀.regs).comeBack (read s.regs 1#5) back (answer.after f S s))
            ((c.rightSide s₀.regs).comeBack (read t.regs 1#5) back' (answer.after f S t))
      | _, _ => false

/-! ## Why the check is right -/

section Sound

variable {c : Calls.Claim} {S : Stack} {s₀ : State}

theorem final_sound {n : Nat} {p q : Point}
    (h : final c S s₀ ((c.leftSide s₀.regs).follow n p) ((c.rightSide s₀.regs).follow n q) = true) :
    c.Differ S s₀ p q := by
  generalize hx : (c.leftSide s₀.regs).follow n p = x at h
  generalize hy : (c.rightSide s₀.regs).follow n q = y at h
  have left {x} (e : (c.leftSide s₀.regs).follow n p = x) (stops : x.stops = true) := Side.stops_of_follow stops e
  have right {y} (e : (c.rightSide s₀.regs).follow n q = y) (stops : y.stops = true) := Side.stops_of_follow stops e
  cases x <;> cases y <;> simp only [final, Bool.false_eq_true] at h
  · rename_i f back s g back' t
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨other, ready, ready'⟩ := of_decide_eq_true h
      exact .event (left hx rfl) (right hy rfl) ready ready' (fun e => other (Option.some.inj e))
    · obtain ⟨rfl, ready, ready', differ⟩ := of_decide_eq_true h
      refine .arguments (left hx rfl) (right hy rfl) ready ready' ?_
      rcases differ with differ | ⟨p, hp, use, k, hk, differ⟩
      · exact .inl differ
      · exact .inr ⟨p, hp, use, k, List.mem_range.1 hk, differ⟩
  · obtain ⟨ready, aligned⟩ := of_decide_eq_true h
    exact .event (left hx rfl) (right hy rfl) ready aligned nofun
  · obtain ⟨aligned, ready⟩ := of_decide_eq_true h
    exact .event (left hx rfl) (right hy rfl) aligned ready nofun
  · rename_i a b
    obtain ⟨alignedLeft, alignedRight, differ⟩ := of_decide_eq_true h
    refine .exit (left hx rfl) (right hy rfl) alignedLeft alignedRight ?_
    rcases differ with differ | ⟨i, hi, differ⟩ | ⟨address, -, differ⟩
    · exact .inl differ
    · exact .inr (.inl ⟨i, List.mem_append.1 hi, differ⟩)
    · exact .inr (.inr ⟨address, differ⟩)

/-- What both sides have in memory, outside of the stack and of the memory that the code may use, is the same. -/
def Agree (c : Calls.Claim) (S : Stack) (s₀ : State) (m m' : Mem) : Prop :=
  ∀ a, ¬ S.Has a → a ∉ regionBytes c s₀ → m a = m' a

theorem untouched {a : Word} (h : a ∉ regionBytes c s₀) : ∀ g ∈ c.function.regions s₀.regs, ¬ g.Has a 1 :=
  fun g hg has => h (List.mem_flatMap.2 ⟨g, hg, mem_bytes has⟩)

theorem AlikeCheck.alike {f : Function} {s t : State} (h : AlikeCheck c s₀ f S s t) (agree : Agree c S s₀ s.mem t.mem) :
    f.Alike S S s t := by
  obtain ⟨ready, ready', registers, region, parts, apart, shape⟩ := h
  refine ⟨ready, ready', fun i hi => registers i ?_, fun a b hab => ?_, fun a b a' b' hab hab' => ?_⟩
  · rcases hi with hi | hi | hi | hi <;> simp [hi]
  · cases hab with
    | part hp hn => exact parts _ (mem_pairs hp hn)
    | outside notS _ =>
      by_cases inside : a ∈ regionBytes c s₀
      · exact region a inside notS
      · exact agree a notS inside
  · cases hab with
    | @part p hp k hk =>
      have x := mem_pairs (r := s.regs) (q := t.regs) hp hk
      cases hab' with
      | part hp' hk' => exact shape _ x _ (mem_pairs hp' hk')
      | outside notS _ =>
        rcases apart _ x with same | ⟨inside, inside'⟩
        · exact ⟨fun e => same.symm.trans e, fun e => same.trans e⟩
        · exact ⟨fun e => absurd (e ▸ inside) notS, fun e => absurd (e ▸ inside') notS⟩
    | outside notS _ =>
      cases hab' with
      | outside => exact Iff.rfl
      | @part p hp k hk =>
        rcases apart _ (mem_pairs (r := s.regs) (q := t.regs) hp hk) with same | ⟨inside, inside'⟩
        · exact ⟨fun e => e.trans same, fun e => e.trans same.symm⟩
        · exact ⟨fun e => absurd (e ▸ inside) notS, fun e => absurd (e ▸ inside') notS⟩

theorem leftover_mem {f : Function} {r : Regs} {a : Word} (ready : f.Ready S r) (h : f.Leftover S r a) :
    a ∈ addresses S ++ f.memory.flatMap (fun p => bytes (p.region r)) := by
  rcases h.1 with free | ⟨p, hp, has⟩
  · exact List.mem_append_left _ (mem_addresses ⟨free.1, Nat.lt_of_lt_of_le free.2 ready.inside⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, mem_bytes has⟩)

theorem LaterCheck.answers {f : Function} {s t : State} {answer : Answer}
    (h : LaterCheck c s₀ f S s t (answer.after f S s) (answer.after f S t)) (agree : Agree c S s₀ s.mem t.mem) :
    f.Alike S S s t ∧ f.Answers S S s t (answer.after f S s) (answer.after f S t) ∧
      (∀ i, i ∉ kept → read (answer.after f S s).regs i = read (answer.after f S t).regs i) ∧
      ∀ a, f.Leftover S s.regs a → f.Leftover S t.regs a → (answer.after f S s).mem a = (answer.after f S t).mem a := by
  obtain ⟨alike, -, keptLeft, keptRight, stackLeft, stackRight, results, parts, others, leftovers⟩ := h
  have ready := alike.1
  refine ⟨alike.alike agree, ⟨⟨keptLeft, fun a has => stackLeft a (mem_addresses has)⟩,
    ⟨keptRight, fun a has => stackRight a (mem_addresses has)⟩, results, fun a b hab => ?_⟩,
    fun i hi => others i (mem_allRegs i) hi, fun a hs ht => leftovers a (leftover_mem ready hs) hs ht⟩
  cases hab with
  | part hp hn => exact parts _ (mem_pairs hp hn)
  | outside notS _ =>
    show answer.byteAfter f S s.regs a (s.mem a) = answer.byteAfter f S t.regs a (t.mem a)
    rw [Answer.byteAfter_outside _ _ _ _ notS, Answer.byteAfter_outside _ _ _ _ notS]

theorem final_stuck (y : Point) : final c S s₀ .stuck y = false := by
  cases y <;> rfl

theorem follow_stuck (side : Side) (n : Nat) : side.follow n .stuck = .stuck := by
  cases n <;> rfl

theorem check_stuck {n : Nat} (answers : List Answer) (q : Point) : check c S s₀ n answers .stuck q = false := by
  cases answers with
  | nil => simp only [check, follow_stuck, final_stuck]
  | cons answer rest => simp only [check, follow_stuck, final_stuck, Bool.false_or]

theorem check_stuck_right {n : Nat} (answers : List Answer) (p : Point) :
    check c S s₀ n answers p .stuck = false := by
  have final_right (x : Point) : final c S s₀ x .stuck = false := by
    cases x <;> rfl
  cases answers with
  | nil => simp only [check, follow_stuck, final_right]
  | cons answer rest =>
    simp only [check, follow_stuck, final_right, Bool.false_or]
    split
    · rename_i e
      cases e
    · rfl

theorem check_sound {n : Nat} (answers : List Answer) :
    ∀ {p q : Point}, Agree c S s₀ p.state.mem q.state.mem → check c S s₀ n answers p q = true → c.Differ S s₀ p q := by
  induction answers with
  | nil => exact fun _ h => final_sound h
  | cons answer rest ih =>
    intro p q agree h
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · exact final_sound h
    generalize hx : (c.leftSide s₀.regs).follow n p = x at h
    generalize hy : (c.rightSide s₀.regs).follow n q = y at h
    cases x <;> cases y <;> simp only [Bool.false_eq_true] at h
    rename_i f back s g back' t
    obtain ⟨h, rest⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨rfl, later⟩ := of_decide_eq_true h
    have left : (c.leftSide s₀.regs).Stops p (.call f back s) := Side.stops_of_follow rfl hx
    have right : (c.rightSide s₀.regs).Stops q (.call f back' t) := Side.stops_of_follow rfl hy
    have agreeHere : Agree c S s₀ s.mem t.mem := fun a notS notR =>
      (left.mem fun g hg _ => untouched notR g hg).trans ((agree a notS notR).trans (right.mem fun g hg _ => untouched notR g hg).symm)
    obtain ⟨alike, answers, registers, leftovers⟩ := later.answers agreeHere
    refine .later left right alike later.2.1 answers registers leftovers (ih ?_ rest)
    rcases Side.comeBack_state (c.leftSide s₀.regs) (read s.regs 1#5) back (answer.after f S s) with e | e
    · rw [e, check_stuck] at rest
      cases rest
    rcases Side.comeBack_state (c.rightSide s₀.regs) (read t.regs 1#5) back' (answer.after f S t) with e' | e'
    · rw [e', check_stuck_right] at rest
      cases rest
    intro a notS _
    rw [e, e']
    show answer.byteAfter f S s.regs a (s.mem a) = answer.byteAfter f S t.regs a (t.mem a)
    rw [Answer.byteAfter_outside _ _ _ _ notS, Answer.byteAfter_outside _ _ _ _ notS]

end Sound

/--
A difference that the check finds is a proof of `Different`: the two sides run on the stack `S` from the state `s`,
the called functions answer `answers`, and each side takes at most `n` instructions from one call to the next.
-/
theorem different_of_check {c : Calls.Claim} {S : Stack} {s : State} {n : Nat} {answers : List Answer}
    (h : (decide (c.function.Ready S s.regs) &&
      check c S s n answers (.at c.function.left [] s) (.at c.function.right [] s)) = true) : c.Different := by
  obtain ⟨ready, h⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨S, s, of_decide_eq_true ready, check_sound answers (fun _ _ _ => rfl) h⟩

end Matchmark.Prove.CallCheck
