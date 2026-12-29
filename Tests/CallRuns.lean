/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallRuns
import Tests.Suite

/-!
# Tests of trial runs of code with calls
-/

set_option autoImplicit false

namespace Tests.CallRuns

open Matchmark RV32 Matchmark.Calls Matchmark.Prove
open Matchmark.Prove.CallRuns (Answer madeUp)

/-! ## Made-up answers -/

/-- A function with parts of every use: on the stack, two of them in part on top of each other, and behind `a0` -/
private def all : Function :=
  { name := "g", left := 0x3000#32, right := 0x4000#32, args := [10#5], results := [10#5, 9#5], stack := 32,
    memory := [⟨10#5, 0#32, 4, .write⟩, ⟨2#5, 0#32, 4, .read⟩, ⟨2#5, 4#32, 4, .write⟩, ⟨2#5, 8#32, 4, .fill⟩,
      ⟨2#5, 12#32, 4, .scratch⟩, ⟨2#5, 14#32, 4, .read⟩, ⟨2#5, 16#32, 8, .read⟩, ⟨2#5, 20#32, 4, .write⟩] }

private def stack : Stack := ⟨0x7000, 0x8000⟩

/-- Registers with this stack pointer, a number of its own in each other register, and 0x9000 in `a0` -/
private def registers (sp : Word) : Regs :=
  fun i => if i = 2#5 then sp else if i = 10#5 then 0x9000#32 else .ofNat 32 (1000 + i.toNat)

private def addresses (first count : Nat) : List Word := (List.range' first count).map (.ofNat 32)

/-- What one made-up answer does to two calls whose stack pointers differ. All but the last checks are `Answers`. -/
private def answers (seed : Nat) : List Result :=
  let answer := madeUp seed 0
  let l := registers 0x7f00#32
  let r := registers 0x7e00#32
  let before (a : Word) : BitVec 8 := .ofNat 8 a.toNat
  let afterL (a : Word) := answer.byteAfter all stack l a (before a)
  let afterR (a : Word) := answer.byteAfter all stack r a (before a)
  let outside := addresses 0x9000 64 ++ addresses 0x6fc0 64 ++ addresses 0x8000 64
  let places := addresses 0x7000 0x1000 ++ outside
  let regs := (List.range 32).map (BitVec.ofNat 5)
  let among (q : Regs) (a : Word) : List Memory := all.memory.filter fun p => decide ((p.region q).Has a 1)
  let stays (q : Regs) (a : Word) := decide (stack.Has a) && !decide (stack.Free q a) &&
    (among q a).all (·.use == .read)
  let leftover (q : Regs) (a : Word) := (decide (stack.Free q a) || !(among q a).isEmpty) &&
    (among q a).all (·.use == .scratch)
  let partners (p : Memory) : List (Word × Word) :=
    (List.range p.size).map fun n => ((p.region l).base + .ofNat 32 n, (p.region r).base + .ofNat 32 n)
  [check "protected registers stay" (regs.all fun i => i ∉ kept || i ∈ all.results ||
      (answer.registerAfter all l i == read l i || i == 0#5) && (answer.registerAfter all r i == read r i || i == 0#5)),
    check "both sides get the same numbers in the results and in the registers that are not protected"
      (regs.all fun i => i ∈ kept && i ∉ all.results || answer.registerAfter all l i == answer.registerAfter all r i),
    check "a result changes" (answer.registerAfter all l 10#5 != 0x9000#32),
    check "a protected result changes" (answer.registerAfter all l 9#5 != read l 9#5),
    check "a register that is not protected changes" (answer.registerAfter all l 5#5 != read l 5#5),
    check "the stack of the caller stays, except for what the function writes to"
      (places.all fun a => (!stays l a || afterL a == before a) && (!stays r a || afterR a == before a)),
    check "the parts hold the same on both sides" ((all.memory.filter (·.use != .scratch)).all fun p =>
      (partners p).all fun (a, b) => afterL a == afterR b),
    check "memory outside of the stack is the same on both sides" (outside.all fun a => afterL a == afterR a),
    check "what is left over is the same on both sides at the same address"
      (places.all fun a => !(leftover l a && leftover r a) || afterL a == afterR a),
    check "memory outside of the stack changes" ((addresses 0x9100 16).any fun a => afterL a != before a),
    check "memory below the stack pointer changes" ((addresses 0x7d00 16).any fun a => afterL a != before a),
    check "each part that the function writes to changes"
      ((all.memory.filter (·.use != .read)).all fun p => (partners p).any fun (a, _) => afterL a != before a),
    check "the next call answers something else"
      ((madeUp seed 1).byte 0x9100#32 != answer.byte 0x9100#32 ||
        (madeUp seed 1).register 10#5 != answer.register 10#5)]

def suite : Suite where
  name := "runs with calls"
  run _ := return .all ([1, 2, 3].flatMap answers)

end Tests.CallRuns
