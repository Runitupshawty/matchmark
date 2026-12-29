/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls

/-!
Two pairs of functions with calls and a proof of the answer for each. The judge gets these proofs too, so this
module imports only Matchmark's lemmas. The machine code is from an assembler.
-/

namespace Tests.Calls

open Matchmark RV32 Matchmark.Calls

/-- The function that is compared. Its code starts at 0x1000 on the left and at 0x2000 on the right. -/
def f : Function :=
  { name := "f", left := 0x1000#32, right := 0x2000#32, args := [], results := [], stack := 64 }

/-- A function that it calls. Each build has it at another address. -/
def g : Function :=
  { name := "g", left := 0x3000#32, right := 0x4000#32, args := [], results := [], stack := 32 }

def h : Function :=
  { name := "h", left := 0x3100#32, right := 0x4100#32, args := [], results := [], stack := 32 }

def claim (f : Function) (left right : List Word) (calls : List Function) : Matchmark.Calls.Claim :=
  ⟨f, [⟨0x1000#32, left.map .word⟩], [⟨0x2000#32, right.map .word⟩], calls⟩

def stack : Stack := ⟨0x7000, 0x8000⟩

/-- One call of `f`: the return address is 0x100, and the stack pointer 0x7f00. -/
def start : State :=
  ⟨fun i => if i = 1#5 then 0x100#32 else if i = 2#5 then 0x7f00#32 else 0#32, fun _ => 0#8⟩

/-- Two calls in the other order: `g(); h();` and `h(); g();` -/
def otherOrder : Matchmark.Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x0f4020ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x0f8020ef#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [g, h]

theorem other_order : otherOrder.Different :=
  ⟨stack, start, by decide, .event (Side.stops_at_call 3 (f := g) (by decide))
    (Side.stops_at_call 3 (f := h) (by decide)) (by decide : g.Ready ..) (by decide : h.Ready ..)
    (by decide : some g ≠ some h)⟩

/-! ## The same calls, with other calculations around them -/

def gNumber : Function := { g with args := [10#5], results := [10#5] }

/--
`return g(2 * x) + 1;` The left side has a shift, a stack frame of 16 bytes and the return address at `12(sp)`. The
right side has an addition, a frame of 32 bytes and the return address at `28(sp)`.
-/
def twice : Matchmark.Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00151513#32, 0x7f5010ef#32, 0x00c12083#32, 0x00150513#32, 0x01010113#32,
    0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00150513#32, 0x01c12083#32, 0x02010113#32,
    0x00008067#32]
  [gNumber]


/-- The four bytes just below the stack pointer are in the part of the stack that `f` may use. -/
private theorem slot {sp a : Word} (aligned : sp.toNat % 16 = 0) (ha : a = sp - 4#32)
    (store : Bool) : allowed [⟨sp - 64#32, 64, true⟩] a 4 store = true := by
  subst ha
  have multiple : (sp - 4#32).toNat % 4 = 0 := by bv_omega
  have inside : (sp - 4#32 - (sp - 64#32)).toNat + 4 ≤ 64 := by bv_omega
  exact Bool.and_eq_true_iff.2 ⟨decide_eq_true multiple, List.any_eq_true.2 ⟨_, .head _,
    Bool.and_eq_true_iff.2 ⟨decide_eq_true inside, by cases store <;> rfl⟩⟩⟩

/-- What both sides have in common when they call `g`: a frame of this size with the return address at its end. -/
private structure AtCall (s : State) (frame : Word) (c : State) : Prop where
  size : frame = 16#32 ∨ frame = 32#32
  sp : RV32.read c.regs 2#5 = RV32.read s.regs 2#5 - frame
  others : ∀ i, i ≠ 1#5 → i ≠ 2#5 → i ≠ 10#5 → RV32.read c.regs i = RV32.read s.regs i
  mem : c.mem = writeMem s.mem (RV32.read s.regs 2#5 - 4#32) (RV32.read s.regs 1#5) 4

section Call

variable {S : Stack} {s c c' : State} {frame : Word}

private theorem AtCall.ready (h : AtCall s frame c) (ready : twice.function.Ready S s.regs) :
    gNumber.Ready S c.regs := by
  have aligned := ready.aligned
  have room : S.low + 64 ≤ _ := ready.room
  have inside := ready.inside
  refine ⟨?_, ?_, ?_, nofun, nofun, nofun⟩ <;> rw [h.sp] <;> rcases h.size with rfl | rfl
  · bv_omega
  · bv_omega
  · show S.low + 32 ≤ _; bv_omega
  · show S.low + 32 ≤ _; bv_omega
  · bv_omega
  · bv_omega

/-- The bytes that `f` leaves alone before the call -/
private theorem AtCall.other_byte (h : AtCall s frame c) (ready : twice.function.Ready S s.regs) {a : Word}
    (ha : a.toNat < S.low ∨ (RV32.read s.regs 2#5).toNat ≤ a.toNat) : c.mem a = s.mem a := by
  have room : S.low + 64 ≤ _ := ready.room
  rw [h.mem]
  refine Prove.write_other _ _ _ _ _ fun k hk => ?_
  rintro rfl
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> bv_omega

/-- After the call the return address is still there. -/
private theorem AtCall.back (h : AtCall s frame c) (ready : twice.function.Ready S s.regs)
    (keeps : gNumber.Keeps S c c') :
    readMem c'.mem (RV32.read s.regs 2#5 - 4#32) 4 = RV32.read s.regs 1#5 := by
  have room : S.low + 64 ≤ _ := ready.room
  have inside := ready.inside
  rw [Prove.read_same (m' := c.mem) fun k hk => keeps.bytes _ ?_ ?_ nofun, h.mem, Prove.read_write_four]
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    constructor <;> rcases this with rfl | rfl | rfl | rfl <;> bv_omega
  · rintro ⟨_, below⟩
    rw [h.sp] at below
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h.size with rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl <;> bv_omega

/-- What `f` leaves as it was, when it gives back its frame after the call -/
private theorem AtCall.keeps (h : AtCall s frame c) (ready : twice.function.Ready S s.regs)
    (keeps : gNumber.Keeps S c c') {r : Regs} (sp : RV32.read r 2#5 = RV32.read c'.regs 2#5 + frame)
    (others : ∀ i, i ≠ 1#5 → i ≠ 2#5 → i ≠ 10#5 → RV32.read r i = RV32.read c'.regs i) :
    twice.function.Keeps S s ⟨r, c'.mem⟩ := by
  refine ⟨fun i hi notResult => ?_, fun a has notFree _ => ?_⟩
  · have notTen : i ≠ 10#5 := fun h => notResult (h ▸ .head _)
    by_cases two : i = 2#5
    · subst two
      show RV32.read r 2#5 = _
      rw [sp, keeps.registers _ hi (by decide), h.sp, BitVec.sub_add_cancel]
    · have notOne : i ≠ 1#5 := by
        rintro rfl
        exact absurd hi (by decide)
      show RV32.read r i = _
      rw [others i notOne two notTen, keeps.registers i hi notResult, h.others i notOne two notTen]
  · have above : (RV32.read s.regs 2#5).toNat ≤ a.toNat := Nat.le_of_not_lt fun below => notFree ⟨has.1, below⟩
    refine (keeps.bytes a has (fun free => ?_) nofun).trans (h.other_byte ready (.inr above))
    have below := free.2
    have room : S.low + 64 ≤ _ := ready.room
    rw [h.sp] at below
    rcases h.size with rfl | rfl <;> bv_omega

end Call

/-- The registers when the left side calls `g`, except for `ra`. -/
private def argLeft (r : Regs) : Regs :=
  exec (exec r (.imm .add 2#5 2#5 0xfffffff0#32)) (.imm .sll 10#5 10#5 1#32)

private def argRight (r : Regs) : Regs :=
  exec (exec r (.imm .add 2#5 2#5 0xffffffe0#32)) (.reg .add 10#5 10#5 10#5)

private def callLeft (s : State) : State :=
  ⟨write (argLeft s.regs) 1#5 0x1010#32,
    writeMem s.mem (RV32.read s.regs 2#5 + 0xfffffff0#32 + 12#32) (RV32.read s.regs 1#5) 4⟩

private def callRight (s : State) : State :=
  ⟨write (argRight s.regs) 1#5 0x2010#32,
    writeMem s.mem (RV32.read s.regs 2#5 + 0xffffffe0#32 + 28#32) (RV32.read s.regs 1#5) 4⟩

private theorem left_call {S : Stack} {s : State} (ready : twice.function.Ready S s.regs) :
    (twice.leftSide s.regs).Stops (.at 0x1000#32 [] s) (.call gNumber [0x1010#32] (callLeft s)) :=
  stops_plain (pc' := 0x1004#32) (.imm .add 2#5 2#5 0xfffffff0#32) rfl rfl rfl rfl (fun _ => rfl) <|
  stops_store (pc' := 0x1008#32) (op := .word) (base := 2#5) (source := 1#5) (offset := 12#32) rfl rfl rfl
    (fun _ => rfl) (slot ready.aligned (by
      show RV32.read s.regs 2#5 + 0xfffffff0#32 + 12#32 = _
      bv_omega) true) <|
  stops_plain (pc' := 0x100c#32) (.imm .sll 10#5 10#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
  stops_call (offset := 0x1ff4#32) rfl rfl (fun _ => rfl)

private theorem right_call {S : Stack} {s : State} (ready : twice.function.Ready S s.regs) :
    (twice.rightSide s.regs).Stops (.at 0x2000#32 [] s) (.call gNumber [0x2010#32] (callRight s)) :=
  stops_plain (pc' := 0x2004#32) (.imm .add 2#5 2#5 0xffffffe0#32) rfl rfl rfl rfl (fun _ => rfl) <|
  stops_store (pc' := 0x2008#32) (op := .word) (base := 2#5) (source := 1#5) (offset := 28#32) rfl rfl rfl
    (fun _ => rfl) (slot ready.aligned (by
      show RV32.read s.regs 2#5 + 0xffffffe0#32 + 28#32 = _
      bv_omega) true) <|
  stops_plain (pc' := 0x200c#32) (.reg .add 10#5 10#5 10#5) rfl rfl rfl rfl (fun _ => rfl) <|
  stops_call (offset := 0x1ff4#32) rfl rfl (fun _ => rfl)

private theorem at_left (s : State) : AtCall s 16#32 (callLeft s) := by
  refine ⟨.inl rfl, ?_, fun i one two ten => ?_, ?_⟩
  · show RV32.read s.regs 2#5 + 0xfffffff0#32 = _
    bv_omega
  · simp [callLeft, argLeft, exec, RV32.read, write, one, two, ten]
  · have slot : RV32.read s.regs 2#5 + 0xfffffff0#32 + 12#32 = RV32.read s.regs 2#5 - 4#32 := by bv_omega
    exact congrArg (writeMem s.mem · (RV32.read s.regs 1#5) 4) slot

private theorem at_right (s : State) : AtCall s 32#32 (callRight s) := by
  refine ⟨.inr rfl, ?_, fun i one two ten => ?_, ?_⟩
  · show RV32.read s.regs 2#5 + 0xffffffe0#32 = _
    bv_omega
  · simp [callRight, argRight, exec, RV32.read, write, one, two, ten]
  · have slot : RV32.read s.regs 2#5 + 0xffffffe0#32 + 28#32 = RV32.read s.regs 2#5 - 4#32 := by bv_omega
    exact congrArg (writeMem s.mem · (RV32.read s.regs 1#5) 4) slot

/-- How the left side ends when `g` returns in the state `s'`. -/
private def endLeft (s' : State) : Exit :=
  let r := write s'.regs 1#5 (readMem s'.mem (RV32.read s'.regs 2#5 + 12#32) 4)
  let r := exec (exec r (.imm .add 10#5 10#5 1#32)) (.imm .add 2#5 2#5 16#32)
  ⟨RV32.read r 1#5 &&& 0xfffffffe#32, r, s'.mem⟩

private def endRight (t' : State) : Exit :=
  let r := exec t'.regs (.imm .add 10#5 10#5 1#32)
  let r := exec (write r 1#5 (readMem t'.mem (RV32.read r 2#5 + 28#32) 4)) (.imm .add 2#5 2#5 32#32)
  ⟨RV32.read r 1#5 &&& 0xfffffffe#32, r, t'.mem⟩

private theorem left_end {S : Stack} {s s' : State} (ready : twice.function.Ready S s.regs)
    (keeps : gNumber.Keeps S (callLeft s) s') :
    (twice.leftSide s.regs).Stops (.at 0x1010#32 [] s') (.exit (endLeft s')) := by
  have sp : RV32.read s'.regs 2#5 = RV32.read s.regs 2#5 - 16#32 :=
    (keeps.registers _ (by decide) (by decide)).trans (at_left s).sp
  exact stops_load (pc' := 0x1014#32) (op := .word) (base := 2#5) (rd := 1#5) (offset := 12#32) rfl rfl rfl
      (fun _ => rfl) (slot ready.aligned (by rw [sp]; bv_omega) false) <|
    stops_plain (pc' := 0x1018#32) (.imm .add 10#5 10#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_plain (pc' := 0x101c#32) (.imm .add 2#5 2#5 16#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl

private theorem right_end {T : Stack} {t t' : State} (ready : twice.function.Ready T t.regs)
    (keeps : gNumber.Keeps T (callRight t) t') :
    (twice.rightSide t.regs).Stops (.at 0x2010#32 [] t') (.exit (endRight t')) := by
  have sp : RV32.read t'.regs 2#5 = RV32.read t.regs 2#5 - 32#32 :=
    (keeps.registers _ (by decide) (by decide)).trans (at_right t).sp
  exact stops_plain (pc' := 0x2014#32) (.imm .add 10#5 10#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x2018#32) (op := .word) (base := 2#5) (rd := 1#5) (offset := 28#32) rfl rfl rfl
      (fun _ => rfl) (slot ready.aligned (by
        show RV32.read t'.regs 2#5 + 28#32 = _
        rw [sp]; bv_omega) false) <|
    stops_plain (pc' := 0x201c#32) (.imm .add 2#5 2#5 32#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl

/-- Whatever `g` does with the same number, and wherever the two stacks are, both sides return the same. -/
theorem same_calls : twice.Equivalent := by
  refine ⟨⟨stack, stack, start, start, Function.Ready.alike (by decide)⟩, fun S T s t alike => ?_⟩
  have x : RV32.read s.regs 10#5 = RV32.read t.regs 10#5 := alike.registers _ (.inl (.head _))
  have left := at_left s
  have right := at_right t
  have other {a b : Word} (h : Partners [] S T (callLeft s).regs (callRight t).regs a b) :
      a = b ∧ ¬ S.Has a ∧ ¬ T.Has a := by
    cases h with
    | part hp => cases hp
    | outside notS notT => exact ⟨rfl, notS, notT⟩
  have outside {S : Stack} {r : Regs} {a : Word} (ready : twice.function.Ready S r) (h : ¬ S.Has a) :
      a.toNat < S.low ∨ (RV32.read r 2#5).toNat ≤ a.toNat := by
    have := ready.inside
    unfold Stack.Has at h
    omega
  refine .call (left_call alike.left) (right_call alike.right)
    ⟨left.ready alike.left, right.ready alike.right, ?_, fun a b hab => ?_, fun a b a' b' hab hab' => ?_⟩
    fun _ s' t' answers => ?_
  · rintro i (hi | hi | rfl | rfl)
    · obtain rfl := List.mem_singleton.1 hi
      show RV32.read s.regs 10#5 <<< (1#32 &&& 31#32) = RV32.read t.regs 10#5 + RV32.read t.regs 10#5
      rw [x, BitVec.shiftLeft_eq']
      show RV32.read t.regs 10#5 <<< 1 = _
      bv_omega
    · cases hi
    · exact alike.registers 3#5 (.inr (.inr (.inl rfl)))
    · exact alike.registers 4#5 (.inr (.inr (.inr rfl)))
  · obtain ⟨rfl, notS, notT⟩ := other hab
    rw [left.other_byte alike.left (outside alike.left notS), right.other_byte alike.right (outside alike.right notT)]
    exact alike.bytes a a (.outside notS notT)
  · rw [(other hab).1, (other hab').1]
  · have spLeft := (answers.left.registers 2#5 (by decide) (by decide)).trans left.sp
    have spRight := (answers.right.registers 2#5 (by decide) (by decide)).trans right.sp
    rw [show RV32.read (callLeft s).regs 1#5 = 0x1010#32 from rfl,
      show RV32.read (callRight t).regs 1#5 = 0x2010#32 from rfl]
    refine .exit (a := endLeft s') (b := endRight t') (left_end alike.left answers.left)
      (right_end alike.right answers.right) (congrArg (· &&& 0xfffffffe#32) ?_) (congrArg (· &&& 0xfffffffe#32) ?_)
      ⟨left.keeps alike.left answers.left rfl fun i one two ten => ?_,
        right.keeps alike.right answers.right rfl fun i one two ten => ?_, fun i hi => ?_, fun a b hab => ?_⟩
    · refine .trans ?_ (left.back alike.left answers.left)
      show readMem s'.mem (RV32.read s'.regs 2#5 + 12#32) 4 = _
      rw [spLeft]
      exact congrArg (readMem s'.mem · 4) (by bv_omega)
    · refine .trans ?_ (right.back alike.right answers.right)
      show readMem t'.mem (RV32.read t'.regs 2#5 + 28#32) 4 = _
      rw [spRight]
      exact congrArg (readMem t'.mem · 4) (by bv_omega)
    · simp [endLeft, exec, RV32.read, write, one, two, ten]
    · simp [endRight, exec, RV32.read, write, one, two, ten]
    · obtain rfl := List.mem_singleton.1 hi
      exact congrArg (· + 1#32) (answers.results 10#5 (.head _))
    · cases hab with
      | part hp => cases hp
      | outside notS notT => exact answers.bytes a a (.outside notS notT)

end Tests.Calls
