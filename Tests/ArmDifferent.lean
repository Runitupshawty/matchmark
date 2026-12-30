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

/-- `cmp r0, r1` and a branch: r0 ends as 1 if it is taken and as 0 if not. -/
private def which (left right : BitVec 8) : Armv6M.Claim :=
  let code (c : BitVec 8) := [0x4288, c ++ 0x01#8, 0x2000, 0x4770, 0x2001, 0x4770]
  ⟨code left, code right, [], [], false, false⟩

/-- `cmp r0, r1`, a branch over the next instruction, `mov r0, r1`: r0 ends as the larger number. -/
private def greater (left right : BitVec 8) : Armv6M.Claim :=
  claim [0x4288, left ++ 0x00#8, 0x4608] [0x4288, right ++ 0x00#8, 0x4608]

/-- `movs r1, #n`, then `adds r0, #1; subs r1, #1; bne` back to the addition, and `bx lr` -/
private def rounds (n : BitVec 8) : List (BitVec 16) := [0x21#8 ++ n, 0x3001, 0x3901, 0xd1fc, 0x4770]

/--
Runs the code with the model's own `step`, each step from the registers that the one before left. The first number
is how many steps are left.
-/
private def runModel (code : List (BitVec 16)) : Nat → Nat → State → Option Exit
  | 0, _, _ => none
  | n + 1, index, s =>
    match step code false index s with
    | some (.exit e) => some e
    | some (.at next s) =>
      -- the registers as a list of numbers, or each step would ask all steps before it
      let regs := (List.ofFn s.regs).toArray
      runModel code n next ⟨fun r => regs[r.val]!, s.flags⟩
    | none => none

/--
Compare the fast runner and the one that proofs use with the model on made-up code with branches. A branch can lead
to every place in the code, to the halfword behind it and to the one before it.
-/
private def madeUpBranches (count : Nat) : Result := Id.run do
  let ops : Array (BitVec 16) := #[0x1840, 0x1a40, 0x2000, 0x2003, 0x3001, 0x3801, 0x3901, 0x4288, 0x4281, 0x2800,
    0x4208, 0x42c8, 0x4148, 0x40c8, 0x4601, 0x4673, 0xbf00, 0x4348, 0xf000]
  let mut seed : UInt64 := 23
  let mut checks := []
  let mut returned := 0
  for _ in [:count] do
    let mut sides : List (List (BitVec 16)) := []
    for _ in [:2] do
      let mut code := []
      for place in [:7] do
        seed := seed * 6364136223846793005 + 1442695040888963407
        let choice := (seed >>> 32).toNat
        -- the places from -1 to 8, for a list of eight halfwords
        let offset : Int := (choice / 256 % 10 : Nat) - 1 - (place + 2 : Nat)
        code := code ++ [match choice % 8 with
          | 0 | 1 | 2 => 0xd#4 ++ BitVec.ofNat 4 (choice / 4096 % 14) ++ BitVec.ofInt 8 offset
          | 3 => 0x1c#5 ++ BitVec.ofInt 11 offset
          | 4 => if choice / 256 % 4 = 0 then 0x4718 else 0x4770
          | _ => ops[choice / 256 % ops.size]!]
      sides := sides ++ [code ++ [0x4770]]
    seed := seed * 6364136223846793005 + 1442695040888963407
    let small (shift : UInt64) := BitVec.ofNat 32 ((seed >>> shift).toNat % 8) - 3#32
    let mut v := (((initial.set! 0 (small 32)).set! 1 (small 36)).set! 2 (small 40)).set! 3 (small 44)
    for i in [15, 16, 17, 18] do v := v.set! i (BitVec.ofNat 32 ((seed >>> (33 + i).toUInt64).toNat % 2))
    let c : Armv6M.Claim := ⟨sides[0]!, sides[1]!, [], [], true, false⟩
    let limit := ArmDifferent.stepLimit c
    let s := ArmDifferent.state v
    let ends := (runModel c.left limit 0 s, runModel c.right limit 0 s)
    let expected := match ends with
      | (some a, some b) => decide (c.Allows s ∧ ¬ c.Agree a b)
      | _ => false
    if ends.1.isSome && ends.2.isSome then returned := returned + 1
    checks := check s!"runs agree on {repr c.left} and {repr c.right} from {repr v}"
      (ArmDifferent.showsFast c v == expected && armShows c s limit == expected) :: checks
  return .all (check s!"{returned} of {count} made-up pairs return on both sides" (5 * returned > count) :: checks)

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
  ("flag condition", claim [0x40c8] [0x1882] true allRegs [.eq 0 0, .eq 1 0, .flag .c true]),
  ("a comparison that counts equal numbers in", which 0xda 0xdc),
  ("a signed and an unsigned comparison", greater 0xda 0xd2),
  -- in the smaller number of rounds, r0 ends one lower
  ("a loop of 100 rounds and one of 99", ⟨rounds 100, rounds 99, [], [], false, false⟩),
  ("a loop of 255 rounds, and one more step behind it",
    ⟨rounds 255, (rounds 255).dropLast ++ [0x3001, 0x4770], [], [], false, false⟩),
  -- `cmp r0, #0; beq .; adds r0, #1` and the same with `#2`: no end if r0 is 0
  ("a loop without an end for one input", claim [0x2800, 0xd0fe, 0x3001] [0x2800, 0xd0fe, 0x3002]),
  -- `movs r0, #1; bx r3` and `movs r0, #2; bx r3`
  ("a return through r3", ⟨[0x2001, 0x4718], [0x2002, 0x4718], [], [], false, false⟩),
  ("returns through two registers", ⟨[0x4718], [0x4770], [], [], false, false⟩),
  -- `ldr r0, [pc, #0]; b` to the second halfword of the loaded word, which is `bx lr`
  ("a jump into a word that is also loaded",
    ⟨[0x4800, 0xe000, 0x2001, 0x4770], [0x4800, 0xe000, 0x2002, 0x4770], [], [], false, true⟩)]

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
  ("the larger number in two ways", greater 0xda 0xdc),
  ("the same loop", ⟨rounds 100, rounds 100, [], [], false, false⟩),
  ("a loop without an end", ⟨[0xe7fe, 0x4770], [0x4770], [], [], false, false⟩),
  ("the same return through r3", ⟨[0x4718], [0x4718], [], [], false, false⟩),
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
  (claim [0x2000] [0x2001] (assume := [.below 14 1]), some "no input with an odd `lr` meets the conditions"),
  (claim [0x2000] [0x2001] (assume := [.eq 0 5, .flag .c true, .flag .n true, .flag .c false]),
    some "no input meets the conditions flag C = 1 and flag C = 0"),
  (claim [0x2000] [0x2001] (assume := [.bit 0 3 true, .below 1 8, .bit 0 1 true, .below 0 8]),
    some "no input meets the conditions bit 3 of r0 = 1 and r0 below 0x00000008 (unsigned)"),
  (claim [0x2000] [0x2001] (assume := [.bit 14 0 true, .eq 14 4]),
    some "no input meets the conditions bit 0 of lr = 1 and lr = 0x00000004"),
  (claim [0x2000] [0x2001] (assume := [.below 14 0]),
    some "no input meets the condition lr below 0x00000000 (unsigned)"),
  -- `mov lr, r0` gives an odd `lr` to code that starts with an even one
  (claim [0x4686] [0x4686] (assume := [.eq 14 4]), none),
  (claim [0x4686] [0x4686] (assume := [.below 14 1]), none),
  (claim [0x4686] [0x4686] (assume := [.bit 14 0 false]), none),
  (claim [0x4686] [0x4686] (assume := [.eq 0 1, .eq 0 2]),
    some "no input meets the conditions r0 = 0x00000001 and r0 = 0x00000002"),
  -- the words behind `bx lr` are numbers, and need not be instructions
  (⟨loading (words := [0xffff, 0xf000]), loading, [], [], false, true⟩, none),
  (⟨loading, loading, [], [], false, false⟩, some <| "instruction 1 of the left code, 4800, loads a word behind " ++
    "the code, and the claim does not say that the code starts at a multiple of four. Add \"align\": 4 to the " ++
    "claim only if both functions really start at a multiple of four."),
  (⟨loading, loading (words := [0x5678]), [], [], false, true⟩,
    some "instruction 1 of the right code, 4800, loads a word that is not in the listed code"),
  (⟨loading, [0x4801, 0x4770, 0x5678, 0x1234], [], [], false, true⟩,
    some "instruction 1 of the right code, 4801, loads a word that is not in the listed code"),
  (⟨[0xe7fe, 0x4770], [0x4770], [], [], false, false⟩, some <| "the left code does not get to a `bx`. Its " ++
    "instruction 1, e7fe, is `b .+0` (to instruction 1)."),
  (⟨[0x4770], [0x2000, 0xe001, 0x4770], [], [], false, false⟩, some <| "the right code does not get to a `bx`. " ++
    "Its instruction 2, e001, is `b .+6` (leads out of the listed code or into the middle of an instruction)."),
  -- `bl` is two halfwords, and the branch leads to the second
  (⟨[0xe001, 0xbf00, 0xf000, 0xf802, 0x4770], [0x4770], [], [], false, false⟩, some <| "the left code does not " ++
    "get to a `bx`. Its instruction 1, e001, is `b .+6` (leads out of the listed code or into the middle of an " ++
    "instruction)."),
  -- one way through the code that returns is enough, with what is not covered on the other
  (⟨[0x2800, 0xd000, 0x4770, 0x4348, 0x4770], [0x4770], [], [], false, false⟩, none),
  -- `bx r3` returns with an even `lr`
  (⟨[0x4718], [0x4718], [.eq 14 4], [], false, false⟩, none),
  -- a branch to the last halfword of the list, and one from there to the first
  (⟨[0xe000, 0x2000, 0x4770], [0xe001, 0x4770, 0x2000, 0xe7fb], [], [], false, false⟩, some <| "the right code " ++
    "does not get to a `bx`. Its instruction 1, e001, is `b .+6` (to instruction 4).")]

/--
Made-up conditions on the four lowest bits of `r0` and `r1` and on the flags `C` and `V`. If some input meets them,
then also one with numbers below 16.
-/
private def madeUpConditions (seed : Nat) : List Armv6M.Cond := Id.run do
  let mut g := mkStdGen seed
  let mut conditions := []
  for _ in List.range (1 + seed % 6) do
    let (reg, g₁) := randNat g 0 1
    let (kind, g₂) := randNat g₁ 0 4
    let (n, g₃) := randNat g₂ 0 15
    g := g₃
    let reg : Reg := if reg = 0 then 0 else 1
    conditions := conditions ++ [match kind with
      | 0 => .eq reg (.ofNat 32 n)
      | 1 => .below reg (.ofNat 32 n)
      | 2 | 3 => .bit reg (.ofNat 32 (n / 4)) (n % 2 == 1)
      | _ => .flag (if n < 8 then .c else .v) (n % 2 == 1)]
  return conditions

/-- Whether some input meets these made-up conditions, by trying all numbers below 16 and both flags. -/
private def someMeets (conditions : List Armv6M.Cond) : Bool :=
  (List.range 16).any fun a => (List.range 16).any fun b => (List.range 4).any fun f =>
    let v := (((initial.set! 0 (.ofNat 32 a)).set! 1 (.ofNat 32 b)).set! 17 (.ofNat 32 (f % 2))).set! 18
      (.ofNat 32 (f / 2))
    conditions.all fun c => decide (c.Holds (ArmDifferent.state v))

/-- What is wrong with the answer for these conditions, if something is. -/
private def wrongObstacle (conditions : List Armv6M.Cond) : Option String :=
  let c := claim [0x2000] [0x2001] (assume := conditions)
  match ArmDifferent.startOf c, ArmDifferent.obstacle c with
  | some v, none =>
    if conditions.all fun c => decide (c.Holds (ArmDifferent.state v)) then none
    else some "the input does not meet the conditions"
  | none, some reason =>
    if someMeets conditions then some "some input meets the conditions"
    else
      -- the text has to come from a shortest list of conditions that contradict each other
      let parts := conditions.foldr (init := [[]]) fun c parts => parts ++ parts.map (c :: ·)
      let shortest := parts.filter fun named =>
        !someMeets named && (List.range named.length).all fun i => someMeets (named.eraseIdx i)
      if shortest.any fun named => reason == contradictionText (named.map ArmDifferent.conditionText) then none
      else some s!"the reason does not fit: {reason}"
  | _, _ => some "an input and an obstacle, or neither"

/-- One condition of each kind. -/
private def eachKind : List Armv6M.Cond :=
  [.eq 0 0x1f, .below 13 0x80000000, .bit 14 0 true, .bit 7 31 false, .flag .n true, .flag .v false]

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
          armShows c (ArmDifferent.state v) (ArmDifferent.stepLimit c) && proof.isOk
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
    let conditions := (List.range 500).map fun seed =>
      let wrong := wrongObstacle (madeUpConditions seed)
      check s!"made-up conditions {seed}: {wrong.getD ""}" wrong.isNone
    let words := " and ".intercalate (eachKind.map ArmDifferent.conditionText)
    let shown := Show.armScope (claim [0x2000] [0x2001] (assume := eachKind))
    let even := initial.set! 14 0
    return .all (madeUp 500 :: madeUpLoads :: madeUpBranches 500 ::
      check "even lr does not return" (!ArmDifferent.showsFast (claim [0x2000] [0x2001]) even) ::
      check s!"conditions in the words of `matchmark show`: {shown}"
        (shown.startsWith s!"Inputs: every input with {words}\n") ::
      shifts ++ highBitShifts ++ found ++ absent ++ obstacles ++ conditions)
end Tests.ArmDifferent
