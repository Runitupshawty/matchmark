/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.CallPairs
import Tests.Suite

/-!
Small pairs of functions that show what the definitions for code with calls mean. Each expected answer is a theorem,
so this file compiles only while the definitions give these answers. The machine code is from an assembler.
-/

namespace Tests.Calls

open Matchmark RV32 Matchmark.Calls

/-! ## Instructions -/

/-- `jal ra` and `c.jal`, and how far each of them jumps -/
private def jumps : List (Encoded × Word) :=
  [(.word 0x008000ef#32, 8#32), (.word 0xffdff0ef#32, 0xfffffffc#32), (.word 0x7ffff0ef#32, 0xffffe#32),
    (.word 0x800000ef#32, 0xfff00000#32), (.half 0x2009#16, 2#32), (.half 0x3ffd#16, 0xfffffffe#32),
    (.half 0x2ffd#16, 0x7fe#32), (.half 0x3001#16, 0xfffff800#32), (.half 0x2101#16, 0x400#32),
    (.half 0x3ff1#16, 0xffffffdc#32)]

theorem calls_are_found : ∀ i ∈ jumps, callOffset i.1 = some i.2 := by decide +kernel

/-- `jal zero`, `jal t0`, `jalr ra, 0(ra)`, `c.j` and `c.li a0, 0` -/
theorem others_are_no_calls : ∀ i ∈ [Encoded.word 0x0080006f#32, .word 0x008002ef#32, .word 0x000080e7#32,
    .half 0xa009#16, .half 0x4501#16], callOffset i = none := by decide +kernel

/-- Two pieces of code. The first has `c.li a0, 0` and `addi a0, a0, 1`, and the second `ret`. -/
private def pieces : List Piece :=
  [⟨0x1000#32, [.half 0x4501#16, .word 0x00150513#32]⟩, ⟨0x3000#32, [.word 0x00008067#32]⟩]

/-- An address gives an instruction only if it is the first byte of one. -/
theorem fetched : [0xffe#32, 0x1000#32, 0x1002#32, 0x1004#32, 0x1006#32, 0x3000#32].map (fetch pieces) =
    [none, some (.half 0x4501#16), some (.word 0x00150513#32), none, none, some (.word 0x00008067#32)] := by
  decide +kernel

/-! ## Pairs that differ, and one that breaks a rule -/


/-- The state after a call that wrote this byte and left the rest as it was. -/
private def after (s : State) (address : Word) (byte : BitVec 8) : State :=
  ⟨write s.regs 1#5 0#32, fun a => if a = address then byte else s.mem a⟩

/-- A function may write a byte that is its own, or in a part that it gets to write to. -/
private theorem keeps_after {f : Function} {s : State} {address : Word} {byte : BitVec 8}
    (own : stack.Free s.regs address ∨ ∃ p ∈ f.memory, (p.region s.regs).Has address 1 ∧ p.use ≠ .read) :
    f.Keeps stack s (after s address byte) := by
  refine ⟨fun i hi _ => ?_, fun a _ notFree onlyRead => ite_eq_right ?_⟩
  · have other : i ≠ 1#5 := by
      rintro rfl
      exact absurd hi (by decide)
    simp [after, RV32.read, write, other]
  · rintro rfl
    rcases own with free | ⟨p, hp, has, use⟩
    · exact notFree free
    · exact use (onlyRead p hp has)


/-- The left side of a claim after so many instructions -/
private def left (c : Matchmark.Calls.Claim) (n : Nat) : Point :=
  (c.leftSide start.regs).follow n (.at 0x1000#32 [] start)

/-- The right side -/
private def right (c : Matchmark.Calls.Claim) (n : Nat) : Point :=
  (c.rightSide start.regs).follow n (.at 0x2000#32 [] start)

/-- A call that is left out: `g();` and nothing -/
theorem left_out : (claim f
    [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32] [0x00008067#32]
    [g]).Different :=
  ⟨stack, start, by decide, .event (Side.stops_at_call 3 (f := g) (by decide))
    (Side.stops_at_exit 1 (target := 0x100#32) (by decide)) (by decide : g.Ready ..) (by decide : (_ : Word) = _)
    (by decide : some g ≠ none)⟩

/-- `g(&x)`: the address is in `a0`, and `g` reads the number there and writes another one. -/
private def gVariable : Function := { g with memory := [⟨10#5, 0#32, 4, .write⟩] }

/-- `g(…, x)`, where `x` is on the stack -/
private def gArgument : Function := { g with memory := [⟨2#5, 0#32, 4, .scratch⟩] }

/-- Another number in a variable whose address the function gets: `int x = 5; g(&x);` and `int x = 7; g(&x);` -/
theorem other_variable : (claim f
    [0xfe010113#32, 0x00112e23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x7ed010ef#32, 0x01c12083#32,
      0x02010113#32, 0x00008067#32]
    [0xfe010113#32, 0x00112e23#32, 0x00700793#32, 0x00f12623#32, 0x00c10513#32, 0x7ed010ef#32, 0x01c12083#32,
      0x02010113#32, 0x00008067#32]
    [gVariable]).Different :=
  ⟨stack, start, by decide, .arguments (Side.stops_at_call 6 (f := gVariable) (by decide +kernel))
    (Side.stops_at_call 6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (.inr ⟨_, .head _, by decide, 0, by decide, by decide +kernel⟩)⟩

/-- Another number in an argument on the stack: `g(…, 5);` and `g(…, 7);` -/
theorem other_argument : (claim f
    [0xfe010113#32, 0x00112e23#32, 0x00500793#32, 0x00f12023#32, 0x7f1010ef#32, 0x01c12083#32, 0x02010113#32,
      0x00008067#32]
    [0xfe010113#32, 0x00112e23#32, 0x00700793#32, 0x00f12023#32, 0x7f1010ef#32, 0x01c12083#32, 0x02010113#32,
      0x00008067#32]
    [gArgument]).Different :=
  ⟨stack, start, by decide, .arguments (Side.stops_at_call 5 (f := gArgument) (by decide +kernel))
    (Side.stops_at_call 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (.inr ⟨_, .head _, by decide, 0, by decide, by decide +kernel⟩)⟩

/--
A load that moves to the other side of the call: `int x = 5; g(&x); return x;` and
`int x = 5; int y = x; g(&x); return y;`
-/
private def movedLoad : Matchmark.Calls.Claim := claim { f with results := [10#5] }
  [0xfe010113#32, 0x00112e23#32, 0x00812c23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x7e9010ef#32,
    0x00c12403#32, 0x00040513#32, 0x01c12083#32, 0x01812403#32, 0x02010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00812c23#32, 0x00500793#32, 0x00f12623#32, 0x00c10513#32, 0x00c12403#32,
    0x7e5010ef#32, 0x00040513#32, 0x01c12083#32, 0x01812403#32, 0x02010113#32, 0x00008067#32]
  [gVariable]

/-- If `g` makes a 6 of the 5, one side returns 6 and the other 5. -/
theorem moved_load : movedLoad.Different := by
  refine ⟨stack, start, by decide, .later (Side.stops_at_call 7 (f := gVariable) (by decide +kernel))
    (Side.stops_at_call 8 (by decide +kernel)) (s' := after (left movedLoad 7).state 0x7eec#32 6#8)
    (t' := after (right movedLoad 8).state 0x7eec#32 6#8) ?_ rfl ?_ (by decide +kernel) (fun _ _ _ => rfl) ?_⟩
  · exact Function.Ready.alike_of_same (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl
  · exact Function.Alike.answers_of_same (keeps_after (by decide +kernel)) (keeps_after (by decide +kernel))
      (by decide +kernel) nofun rfl
  · exact .exit (Side.stops_at_exit 6 (target := 0x100#32) (by decide +kernel))
      (Side.stops_at_exit 5 (target := 0x100#32) (by decide +kernel)) rfl rfl
      (.inr (.inl ⟨10#5, .inr (.head _), by decide +kernel⟩))

/--
Both sides keep the number from `a1` in two places during `g();`. The left side reads it from its part of the
stack, and the right side from the address below the stack pointer.
-/
private def belowTheStack : Matchmark.Calls.Claim := claim { f with args := [11#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00b12423#32, 0xfeb12e23#32, 0x7f1010ef#32, 0x00812503#32, 0x00c12083#32,
    0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00b12423#32, 0xfeb12e23#32, 0x7f1010ef#32, 0xffc12503#32, 0x00c12083#32,
    0x01010113#32, 0x00008067#32]
  [g]

/-- `g` can use the memory below the stack pointer. If it writes a 1 there, one side returns 0 and the other 1. -/
theorem below_the_stack : belowTheStack.Different := by
  refine ⟨stack, start, by decide, .later (Side.stops_at_call 5 (f := g) (by decide +kernel))
    (Side.stops_at_call 5 (by decide +kernel)) (s' := after (left belowTheStack 5).state 0x7eec#32 1#8)
    (t' := after (right belowTheStack 5).state 0x7eec#32 1#8) ?_ rfl ?_ (by decide +kernel) (fun _ _ _ => rfl) ?_⟩
  · exact Function.Ready.alike_of_same (by decide +kernel) (by decide +kernel) (by decide +kernel) nofun rfl
  · exact Function.Alike.answers_of_same (keeps_after (by decide +kernel)) (keeps_after (by decide +kernel))
      nofun nofun rfl
  · exact .exit (Side.stops_at_exit 4 (target := 0x100#32) (by decide +kernel))
      (Side.stops_at_exit 4 (target := 0x100#32) (by decide +kernel)) rfl rfl
      (.inr (.inl ⟨10#5, .inr (.head _), by decide +kernel⟩))

/--
`return g(1);`, where the claim has the code of `g` too, so the run goes through it. On the left `g(x)` is `x + 1`,
and on the right `x + 2`.
-/
private def withCode : Matchmark.Calls.Claim :=
  let code := [0xff010113#32, 0x00112623#32, 0x00100513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32,
    0x00008067#32]
  ⟨{ f with results := [10#5] },
    [⟨0x1000#32, code⟩, ⟨0x3000#32, [0x00150513#32, 0x00008067#32]⟩],
    [⟨0x2000#32, code⟩, ⟨0x4000#32, [0x00250513#32, 0x00008067#32]⟩], []⟩

theorem other_code : withCode.Different :=
  ⟨stack, start, by decide, .exit (Side.stops_at_exit 9 (target := 0x100#32) (by decide +kernel))
    (Side.stops_at_exit 9 (target := 0x100#32) (by decide +kernel)) rfl rfl
    (.inr (.inl ⟨10#5, .inr (.head _), by decide +kernel⟩))⟩

/-- The same code on both sides, with a stack pointer at the call that is no multiple of 16 -/
private def unaligned : Matchmark.Calls.Claim :=
  let code := [0xff810113#32, 0x00112223#32, 0x7f9010ef#32, 0x00412083#32, 0x00810113#32, 0x00008067#32]
  claim f code code [g]

theorem unaligned_call : ¬ unaligned.Equivalent := by
  intro h
  have stops := Side.stops_at_call (side := unaligned.leftSide start.regs) (p := .at 0x1000#32 [] start) 3 (f := g)
    (by decide +kernel)
  cases h.sameResult stack stack start start (Function.Ready.alike (by decide)) with
  | exit left => cases stops.unique left
  | call left _ alike =>
    cases stops.unique left
    exact absurd alike.left.aligned (by decide +kernel)

/-! ## The edges of the definitions -/

/-- A function keeps `sp`, `gp`, `tp`, `s0`, `s1` and `s2` to `s11`, as the calling convention asks. -/
theorem kept_registers : kept.map (·.toNat) = [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide

/-- A stack has its lowest address, but not the address `high`. -/
theorem stack_ends : ¬ stack.Has 0x6fff#32 ∧ stack.Has 0x7000#32 ∧ stack.Has 0x7fff#32 ∧ ¬ stack.Has 0x8000#32 := by
  decide

/-! ## What counts of the stack of the caller -/

/-- `f` gets one argument on the stack. -/
private def fArgument : Function := { f with stack := 16, memory := [⟨2#5, 0#32, 4, .scratch⟩] }

/-- The left side overwrites the argument with `li t0, 1; sw t0, 0(sp)` and returns. The right side only returns. -/
private def overwritten : Matchmark.Calls.Claim := claim fArgument
  [0x00100293#32, 0x00512023#32, 0x00008067#32] [0x00008067#32] []

/-- The stack cannot end below an argument that lies on it. -/
theorem argument_in_stack : ¬ fArgument.Ready ⟨0x7000, 0x7f00⟩ start.regs := by decide +kernel

/-- What a function leaves in its arguments on the stack does not count, wherever the stacks are. -/
theorem overwritten_argument : overwritten.Equivalent := by
  refine ⟨⟨stack, stack, start, start, Function.Ready.alike (by decide +kernel)⟩, fun S T s t alike => ?_⟩
  have aligned := alike.left.aligned
  let a := RV32.read s.regs 2#5 + 0#32
  let r := exec s.regs (.imm .add 5#5 0#5 1#32)
  let m := writeMem s.mem a (RV32.read r 5#5) 4
  have writable : allowed (overwritten.leftSide s.regs).memory a 4 true = true := by
    have multiple : a.toNat % 4 = 0 := by
      show (RV32.read s.regs 2#5 + 0#32).toNat % 4 = 0
      rw [BitVec.add_zero]; omega
    have inside : (a - a).toNat + 4 ≤ 4 := by simp
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true multiple, List.any_eq_true.2 ⟨_, .tail _ (.head _),
      Bool.and_eq_true_iff.2 ⟨decide_eq_true inside, rfl⟩⟩⟩
  have leftRun : (overwritten.leftSide s.regs).Stops (.at 0x1000#32 [] s)
      (.exit ⟨RV32.read r 1#5 &&& 0xfffffffe#32, r, m⟩) :=
    stops_plain (pc' := 0x1004#32) (.imm .add 5#5 0#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x1008#32) (op := .word) (base := 2#5) (source := 5#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) writable <|
    stops_ret rfl rfl rfl
  have rightRun : (overwritten.rightSide t.regs).Stops (.at 0x2000#32 [] t)
      (.exit ⟨RV32.read t.regs 1#5 &&& 0xfffffffe#32, t.regs, t.mem⟩) := stops_ret rfl rfl rfl
  have inPart : ∀ k < 4, (fArgument.memory[0].region s.regs).Has (a + .ofNat 32 k) 1 := fun k hk => by
    show (a + BitVec.ofNat 32 k - a).toNat + 1 ≤ 4
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have untouched : ∀ b, (∀ k < 4, b ≠ a + .ofNat 32 k) → m b = s.mem b := fun b h =>
    Prove.write_other _ _ _ _ _ h
  refine .exit leftRun rightRun ?_ rfl ⟨⟨fun i hi _ => ?_, fun b _ _ only => untouched b fun k hk same => ?_⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, nofun, fun x y hxy => ?_⟩
  · show RV32.read r 1#5 &&& _ = _
    simp [r, exec, RV32.read, write]
  · have other : i ≠ 5#5 := by
      rintro rfl
      exact absurd hi (by decide)
    simp [r, exec, RV32.read, write, other]
  · cases only _ (.head _) (same ▸ inPart k hk)
  · cases hxy with
    | part hp => cases hp
    | outside notS notT =>
      refine (untouched x fun k hk same => ?_).trans (alike.bytes x x (.outside notS notT))
      exact notS (alike.left.arguments _ (.head _) rfl _ (same ▸ inPart k hk))

/-- `f` gets the address of a place that it may use as it likes. -/
private def scratched : Matchmark.Calls.Claim := claim { f with memory := [⟨10#5, 0#32, 4, .scratch⟩] }
  [0x00100293#32, 0x00552023#32, 0x00008067#32] [0x00008067#32] []

/-- The same as `start`, with an address outside of the stack in `a0` -/
private def pointed : State :=
  ⟨fun i => if i = 10#5 then 0x9000#32 else start.regs i, fun _ => 0#8⟩

/-- What a `scratch` part holds in the end does not count, also outside of the stack. -/
theorem scratch_outside_the_stack :
    ¬ scratched.Differ stack pointed (.at 0x1000#32 [] pointed) (.at 0x2000#32 [] pointed) := by
  have l := Side.stops_at_exit (side := scratched.leftSide pointed.regs) (p := .at 0x1000#32 [] pointed) 3
    (target := 0x100#32) (by decide +kernel)
  have r := Side.stops_at_exit (side := scratched.rightSide pointed.regs) (p := .at 0x2000#32 [] pointed) 1
    (target := 0x100#32) (by decide +kernel)
  intro h
  cases h with
  | exit left right _ _ differ =>
    cases left.unique l
    cases right.unique r
    rcases differ with h | ⟨i, _, h⟩ | ⟨b, h, ⟨_, none⟩ | ⟨p, hp, _, use⟩⟩
    · exact h rfl
    · have other : i ≠ 5#5 := by
        rintro rfl
        rename_i hi
        exact absurd hi (by decide)
      exact h (by
        show RV32.read (exec pointed.regs (.imm .add 5#5 0#5 1#32)) i = RV32.read pointed.regs i
        simp [exec, RV32.read, write, other])
    · refine h (Prove.write_other _ _ _ _ _ fun k hk same => none _ (.head _) ?_)
      subst same
      show (0x9000#32 + BitVec.ofNat 32 k - 0x9000#32).toNat + 1 ≤ 4
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have : k < 4 := hk
      omega
    · obtain rfl := List.mem_singleton.1 hp
      exact use rfl
  | event left right _ _ differ =>
    cases left.unique l
    cases right.unique r
    exact differ rfl
  | arguments left => cases left.unique l
  | later left => cases left.unique l

/-! ## Attempts to pass what a called function could tell apart -/

/-- Both sides have the same code: a stack frame, one instruction and a call of `g`. -/
private def around (f g : Function) (instruction : Word) : Matchmark.Calls.Claim :=
  let code := [0xff010113#32, 0x00112623#32, instruction, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  claim f code code [g]

/-- `start` with another stack pointer -/
private def lower : State :=
  ⟨fun i => if i = 2#5 then 0x7e00#32 else start.regs i, start.mem⟩

/-- `g(&x)` with `a0` as an argument that `g` reads: the address is another one on each side. -/
private def givenAddress : Matchmark.Calls.Claim := around f { g with args := [10#5] } 0x00010513#32

theorem address_as_argument : ¬ givenAddress.Equivalent := by
  intro h
  have l := Side.stops_at_call (side := givenAddress.leftSide start.regs) (p := .at 0x1000#32 [] start) 4
    (f := { g with args := [10#5] }) (by decide +kernel)
  have r := Side.stops_at_call (side := givenAddress.rightSide lower.regs) (p := .at 0x2000#32 [] lower) 4
    (f := { g with args := [10#5] }) (by decide +kernel)
  cases h.sameResult stack stack start lower
      (Function.Ready.alike_of_same (by decide +kernel) (by decide +kernel) (by decide +kernel) nofun rfl) with
  | exit left => cases l.unique left
  | call left right alike =>
    cases l.unique left
    cases r.unique right
    exact absurd (alike.registers 10#5 (.inl (.head _))) (by decide +kernel)

/-- `sw sp, 0(a0)` before the call: an address in the stack is in memory outside of the stacks. -/
private def storedAddress : Matchmark.Calls.Claim :=
  around { f with memory := [⟨10#5, 0#32, 4, .write⟩] } g 0x00252023#32

/-- The same as `start` and `lower`, with an address outside of the stack in `a0` -/
private def to (s : State) : State :=
  ⟨fun i => if i = 10#5 then 0x9000#32 else s.regs i, s.mem⟩

theorem address_in_memory : ¬ storedAddress.Equivalent := by
  intro h
  have l := Side.stops_at_call (side := storedAddress.leftSide (to start).regs) (p := .at 0x1000#32 [] (to start)) 4
    (f := g) (by decide +kernel)
  have r := Side.stops_at_call (side := storedAddress.rightSide (to lower).regs) (p := .at 0x2000#32 [] (to lower)) 4
    (f := g) (by decide +kernel)
  cases h.sameResult stack stack (to start) (to lower)
      (Function.Ready.alike_of_same (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl) with
  | exit left => cases l.unique left
  | call left right alike =>
    cases l.unique left
    cases r.unique right
    exact absurd (alike.bytes 0x9001#32 0x9001#32 (.outside (fun h => absurd h.2 (by decide))
      (fun h => absurd h.2 (by decide)))) (by decide +kernel)

/-- `g(p, q)` reads a number behind each. Only the left side gives it one address twice. -/
private def gTwo : Function := { g with memory := [⟨10#5, 0#32, 4, .read⟩, ⟨11#5, 0#32, 4, .read⟩] }

private def overlapping : Matchmark.Calls.Claim :=
  claim { f with memory := [⟨10#5, 0#32, 4, .read⟩, ⟨10#5, 8#32, 4, .read⟩] }
    [0xff010113#32, 0x00112623#32, 0x00050593#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
    [0xff010113#32, 0x00112623#32, 0x00850593#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
    [gTwo]

theorem overlap_on_one_side : ¬ overlapping.Equivalent := by
  intro h
  have l := Side.stops_at_call (side := overlapping.leftSide (to start).regs) (p := .at 0x1000#32 [] (to start)) 4
    (f := gTwo) (by decide +kernel)
  have r := Side.stops_at_call (side := overlapping.rightSide (to start).regs) (p := .at 0x2000#32 [] (to start)) 4
    (f := gTwo) (by decide +kernel)
  cases h.sameResult stack stack (to start) (to start) (Function.Ready.alike (by decide +kernel)) with
  | exit left => cases l.unique left
  | call left right alike =>
    cases l.unique left
    cases r.unique right
    have both := alike.shape 0x9000#32 0x9000#32 0x9000#32 0x9008#32
      (.part (p := ⟨10#5, 0#32, 4, .read⟩) (.head _) (n := 0) (by decide))
      (.part (p := ⟨11#5, 0#32, 4, .read⟩) (.tail _ (.head _)) (n := 0) (by decide))
    exact absurd (both.1 rfl) (by decide)

end Tests.Calls
