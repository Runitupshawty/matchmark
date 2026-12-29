/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.ArmDifferent
import Tests.Samples

namespace Tests.ArmDifferent
open Matchmark Matchmark.Prove Armv6M Samples

private def claim (left right : List (BitVec 16)) (compareFlags : Bool := false)
    (mayDiffer : List Reg := []) (assume : List Armv6M.Cond := []) : Armv6M.Claim :=
  ⟨left ++ [0x4770#16], right ++ [0x4770#16], assume, mayDiffer, compareFlags, false⟩

private def allRegs : List Reg := List.finRange 15
private def initial : ArmDifferent.Values := (Array.replicate 19 0#32).set! 14 1

/-- Compare the fast runner with the model on many made-up programs and inputs. -/
private def madeUp (count : Nat) : Result := Id.run do
  let ops : Array (BitVec 16) := #[0x1840, 0x1a40, 0x2000, 0x2001, 0x4008, 0x40c8, 0x4088, 0x4108, 0x41c8,
    0x4048, 0x4308, 0x4388,
    0x43c8, 0x1cc8, 0x1ec8, 0x30ff, 0x38ff, 0x4248, 0x0008, 0x0048, 0x07c8, 0x0808, 0x0848,
    0x1008, 0x17c8, 0x4288, 0x4281, 0x2805, 0x42c8, 0x4208, 0x4588, 0x4148, 0x4188,
    0xb208, 0xb248, 0xb288, 0xb2c8, 0xba08, 0xba48, 0xbac8,
    -- `mov` and `add` with high registers, `sp` and `lr` among them, and `nop`
    0x4640, 0x4688, 0x46e6, 0x4685, 0x466f, 0x4686, 0x4601, 0x46c0, 0x44d2, 0x44f5, 0x446d, 0x4408, 0x44e8,
    0x448e, 0x448d, 0xbf00]
  let mut seed : UInt64 := 19
  let next : UInt64 → UInt64 := fun n => n * 6364136223846793005 + 1442695040888963407
  let mut checks := []
  for _ in [:count] do
    seed := next seed
    let a := ops[((seed >>> 32).toNat % ops.size)]!
    seed := next seed
    let b := ops[((seed >>> 32).toNat % ops.size)]!
    seed := next seed
    let v := (((initial.set! 0 (BitVec.ofNat 32 seed.toNat)).set! 1 (BitVec.ofNat 32 (seed >>> 16).toNat)).set! 17
      (BitVec.ofNat 32 (seed.toNat % 2)))
    -- r8 to r12 and `lr` vary too, and `sp` holds a multiple of four as on a processor
    let v := (List.range 7).foldl (fun v i => v.set! (i + 8) (BitVec.ofNat 32 (seed >>> (i + 3).toUInt64).toNat)) v
    let v := v.set! 13 (v[13]! &&& 0xfffffffc#32)
    let c := claim [a] [b] true
    let fast := ArmDifferent.showsFast c v
    let real := armShows c (ArmDifferent.state v) 2
    checks := check s!"fast Arm run agrees on {repr a}, {repr b}" (fast == real) :: checks
  return .all checks

/--
Compare the fast runner with the model on loads: from each register, at a multiple of four and two bytes behind
one, with each offset that reaches the words behind the code and one that does not.
-/
private def madeUpLoads : Result := Id.run do
  let words : List (BitVec 16) := [0x5678, 0x1234, 0xf0f0, 0xf0f0, 0xcdef, 0x89ab, 0x0001, 0x8000]
  let mut checks := []
  for t in List.range 8 do
    for offset in List.range 5 do
      for before in List.range 2 do
        let load : BitVec 16 := 0x4800 ||| BitVec.ofNat 16 (t * 256 + offset)
        let left := List.replicate before 0xbf00 ++ [load, 0x4770] ++ words
        let right := [0x2000 ||| BitVec.ofNat 16 (t * 256 + 7), 0x4770]
        let c : Armv6M.Claim := ⟨left, right, [], [], false, true⟩
        let v := (initial.set! t 0x9e3779b9#32).set! 9 0x2545f491#32
        let fast := ArmDifferent.showsFast c v
        let real := armShows c (ArmDifferent.state v) 3
        checks := check s!"fast Arm run agrees on a load from {repr left}" (fast == real) :: checks
  return .all checks

/-- `ldr r0, [pc, #0]` and `bx lr` with the word 0x12345678 behind them, at the start of code that starts at a
multiple of four, after `before`. -/
private def loading (before : List (BitVec 16) := []) (words : List (BitVec 16) := [0x5678, 0x1234]) :
    List (BitVec 16) :=
  before ++ [0x4800, 0x4770] ++ words

private def shouldFind : List (String × Armv6M.Claim) := [
  ("loads of different words", ⟨loading, loading (words := [0x5679, 0x1234]), [], [], false, true⟩),
  ("a word that differs in its upper half", ⟨loading, loading (words := [0x5678, 0x1235]), [], [], false, true⟩),
  ("the halves of a word exchanged", ⟨loading, loading (words := [0x1234, 0x5678]), [], [], false, true⟩),
  ("the same code two bytes later", ⟨loading, loading [0xbf00], [], [], false, true⟩),
  ("a high register", claim [0x4588] [0x4289] true [] [.eq 1 0]),
  -- `add r8, r9` and `add r9, r8`
  ("a sum into another high register", claim [0x44c8] [0x44c1]),
  -- `mov r8, r1` and nothing
  ("a move to a high register", claim [0x4688] []),
  -- `mov lr, r0`: a return to another address
  ("another return address", claim [0x4686] []),
  -- the return address counts even when `lr` may differ
  ("another return address, with lr under mayDiffer", claim [0x4686] [] false [14]),
  -- `add sp, r1` and `add sp, r2`
  ("a sum into sp", claim [0x448d] [0x4495]),
  ("left shift differs from rotation", claim [0x4088] [0x41c8]),
  ("constant", claim [0x2000] [0x2001]),
  -- the flags are not compared, and the C flag that comes in still counts
  ("sum with carry", claim [0x4148] [0x1840]),
  ("difference with carry", claim [0x4188] [0x1a40]),
  ("sign of a byte", claim [0xb248] [0xb2c8]),
  ("order of the bytes", claim [0xba08] [0xba48]),
  ("flag only", claim [0x2000] [0x2001] true [0]),
  ("initial carry", claim [0x40c8] [0x1882] true allRegs [.eq 0 0, .eq 1 0]),
  ("bit condition", claim [0x4008] [0x2000] false [] [.eq 1 1, .bit 0 0 true]),
  ("below condition", claim [0x4008] [0x2000] false [] [.eq 1 1, .below 0 2]),
  ("flag condition", claim [0x40c8] [0x1882] true allRegs [.eq 0 0, .eq 1 0, .flag .c true])]

private def shouldNotFind : List (String × Armv6M.Claim) := [
  -- `add sp, r1` with r1 zero changes only a value of `sp` that no processor holds
  ("sp that is not a multiple of four", claim [0x448d] [] false [] [.eq 1 0]),
  -- `mov r8, lr; mov lr, r0; add r1, lr; mov lr, r8` and `add r1, r0`
  ("lr saved and put back", claim [0x46f0, 0x4686, 0x4471, 0x46c6] [0x4401] true [8]),
  ("ignored register and flags", claim [0x2000] [0x2001] false [0]),
  ("condition excludes difference", claim [0x4008] [0x2000] false [] [.eq 1 0]),
  ("a sum with carry without one", claim [0x4148] [0x1840] true [] [.flag .c false]),
  ("a difference with carry without a borrow", claim [0x4188] [0x1a40] true [] [.flag .c true]),
  ("the lowest byte in two ways", claim [0xb2c8] [0x20ff, 0x4008]),
  ("impossible condition", claim [0x2000] [0x2001] false [] [.eq 0 1, .eq 0 2]),
  ("no return", ⟨[0x2000], [0x2001], [], [], false, false⟩),
  ("the same word loaded", ⟨loading, loading [0xbf00, 0xbf00] [0x5678, 0x1234], [], [], false, true⟩),
  ("a load without align", ⟨loading, loading (words := [0x5679, 0x1234]), [], [], false, false⟩)]

/-- Claims that no search is started for, and why. -/
private def obstacles : List (Armv6M.Claim × Option String) := [
  (claim [0x2000] [0x2001], none),
  (claim [0x2000, 0xf000] [0x2001], some "the model does not cover instruction 2 of the left code, f000"),
  (claim [0x2000] [0xffff], some "the model does not cover instruction 1 of the right code, ffff"),
  -- what comes after the return is never run
  (⟨[0x2000, 0x4770, 0xf000], [0x2001, 0x4770], [], [], false, false⟩, none),
  (⟨[0x2000, 0x4770], [0x2001], [], [], false, false⟩, some "the right code does not end with `bx lr`"),
  (⟨[], [], [], [], false, false⟩, some "the left code does not end with `bx lr`"),
  (claim [0x2000] [0x2001] (assume := [.eq 14 3]), none),
  (claim [0x2000] [0x2001] (assume := [.eq 14 4]), some "no input with an odd `lr` meets the conditions"),
  (claim [0x2000] [0x2001] (assume := [.flag .c true, .flag .c false]),
    some "no input with an odd `lr` meets the conditions"),
  -- `mov lr, r0` gives an odd `lr` to code that starts with an even one
  (claim [0x4686] [0x4686] (assume := [.eq 14 4]), none),
  (claim [0x4686] [0x4686] (assume := [.eq 0 1, .eq 0 2]), some "no input meets the conditions"),
  -- the words behind `bx lr` are numbers, and need not be instructions
  (⟨loading (words := [0xffff, 0xf000]), loading, [], [], false, true⟩, none),
  (⟨loading, loading, [], [], false, false⟩, some <| "instruction 1 of the left code, 4800, loads a word behind " ++
    "the code, and the claim does not say that the code starts at a multiple of four. Add \"align\": 4 to the " ++
    "claim only if both functions really start at a multiple of four."),
  (⟨loading, loading (words := [0x5678]), [], [], false, true⟩,
    some "instruction 1 of the right code, 4800, loads a word that is not in the listed code"),
  (⟨loading, [0x4801, 0x4770, 0x5678, 0x1234], [], [], false, true⟩,
    some "instruction 1 of the right code, 4801, loads a word that is not in the listed code")]

def suite : Suite where
  name := "Arm difference search"
  run _ := do
    let found ← shouldFind.mapM fun (name, c) => do
      let t ← ArmDifferent.find c 500
      let some v := t.input | return check s!"{name} is found" false
      IO.FS.withTempDir fun dir => do
        let w ← Workshop.setUpArm dir c
        let proof ← ArmDifferent.prove w c v 120
        return check s!"{name} is found and proved: {repr proof}" <|
          armShows c (ArmDifferent.state v) (max c.left.length c.right.length) && proof.isOk
    let absent ← shouldNotFind.mapM fun (name, c) => do
      let t ← ArmDifferent.find c 100
      return check s!"{name} is not reported" t.input.isNone
    let shifts := [0, 32, 33, 256].map fun n =>
      let v := ((initial.set! 1 (BitVec.ofNat 32 n)).set! 16 1).set! 17 1
      let c := claim [0x40c8] [] true
      check s!"shift by {n} agrees with the model" <|
        ArmDifferent.showsFast c v == armShows c (ArmDifferent.state v) 2
    let highBitShifts := [(32, true), (33, false)].map fun (n, expected) =>
      let v := (initial.set! 0 0x80000001#32).set! 1 (BitVec.ofNat 32 n)
      let c := claim [0x40c8] [0x2000] true [0]
      check s!"carry for shift by {n}" <|
        ArmDifferent.showsFast c v == expected && armShows c (ArmDifferent.state v) 2 == expected
    let obstacles := obstacles.map fun (c, reason) =>
      check s!"obstacle: {repr (ArmDifferent.obstacle c)}" (ArmDifferent.obstacle c == reason)
    let even := initial.set! 14 0
    return .all (madeUp 500 :: madeUpLoads ::
      check "even lr does not return" (!ArmDifferent.showsFast (claim [0x2000] [0x2001]) even) ::
      shifts ++ highBitShifts ++ found ++ absent ++ obstacles)
end Tests.ArmDifferent
