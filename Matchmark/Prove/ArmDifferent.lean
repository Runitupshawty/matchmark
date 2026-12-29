/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Fast
import Matchmark.Prove.Obstacle
import Matchmark.Prove.Search
import Matchmark.Prove.ArmRun
import Matchmark.Prove.Workshop
import Matchmark.Show

/-! Searching for a difference in Armv6-M code. -/
set_option autoImplicit false
namespace Matchmark.Prove.ArmDifferent
open Armv6M
abbrev Values := Search.Values
abbrev Input := List (Reg × Word) × Flags

private def flagIndex : Flag → Nat
  | .n => 15 | .z => 16 | .c => 17 | .v => 18

private def flags (v : Values) : Flags :=
  ⟨v[15]! != 0, v[16]! != 0, v[17]! != 0, v[18]! != 0⟩

private def putFlags (v : Values) (f : Flags) : Values :=
  (((v.set! 15 (if f.n then 1 else 0)).set! 16 (if f.z then 1 else 0)).set! 17
    (if f.c then 1 else 0)).set! 18 (if f.v then 1 else 0)

def state (v : Values) : State := ⟨fun r => v[r.val]!, flags v⟩

def input (v : Values) : Input :=
  ((List.finRange 15).filterMap fun r => if v[r.val]! = 0 then none else some (r, v[r.val]!), flags v)

def values (i : Input) : Values :=
  putFlags (i.1.foldl (fun a (r, w) => a.set! r.val w) (.replicate 19 0)) i.2

/-- The registers through which some way through the code returns. -/
def returnRegisters (code : List (BitVec 16)) : List Reg :=
  let reached := Show.armReached code
  (code.zipIdx.filterMap fun (w, index) => match decode w with
    | some (.bx m) => if reached[index]? == some true then some m else none
    | _ => none).eraseDups

/-- Whether the code can return even if `lr` is even at the start: it writes `lr` or returns through another
register. -/
def returnsWithEvenLr (c : Armv6M.Claim) : Bool :=
  ((c.left ++ c.right).any fun w => match decode w with
    | some (.mov d _) | some (.add d _) => d.val == 14
    | _ => false) || (returnRegisters c.left ++ returnRegisters c.right).any (·.val != 14)

/--
The registers that have to equal a value have it, and the bits and flags that have to be one are. All others are
zero, except those of `lr`, which start as they are in this value.
-/
private def smallest (conditions : List Armv6M.Cond) (lr : Word) : Values :=
  conditions.foldl (init := (Array.replicate 19 0#32).set! 14 lr) fun v => fun
    | .eq r w => v.set! r.val w
    | .bit r bit true => v.set! r.val (v[r.val]! ||| (1#32 <<< bit.val))
    | .flag f true => v.set! (flagIndex f) 1
    | .bit _ _ false | .flag _ false | .below .. => v

private def meets (conditions : List Armv6M.Cond) (v : Values) : Bool :=
  conditions.all fun c => decide (c.Holds (state v))

/--
Whether these conditions contradict each other. No register can hold less than in the `smallest` input, and no other
input meets a condition that this one does not meet.
-/
private def contradictory (conditions : List Armv6M.Cond) : Bool :=
  !meets conditions (smallest conditions 0)

/--
An input meeting all conditions. Its `lr` is odd if the conditions let it be, so that `bx lr` returns. If they do not,
there is only an input if `even` allows an even one. The registers in `odd` are odd as well if the conditions let
them be.
-/
def meeting (conditions : List Armv6M.Cond) (even : Bool := false) (odd : List Reg := []) : Option Values := Id.run do
  let candidates := [smallest conditions 1, smallest conditions 0]
  let some start := candidates.find? fun v => (even || (v[14]!).getLsbD 0) && meets conditions v | return none
  let mut v := start
  for r in odd do
    let changed := v.set! r.val (v[r.val]! ||| 1#32)
    -- a processor holds only multiples of four in `sp`
    if r.val != 13 && meets conditions changed then v := changed
  return some v

/-- The input from which the search for this claim starts. -/
def startOf (c : Armv6M.Claim) : Option Values :=
  meeting c.assume (returnsWithEvenLr c) (returnRegisters c.left ++ returnRegisters c.right)

/-- What one instruction does in the search: a calculation, or a load of a word that is known from the code. -/
inductive Op
  | plain (i : Instr)
  | load (t : LowReg) (value : Word)

private def calculate (v : Values) (i : Instr) : Values := Id.run do
  let f := flags v
  let get (r : LowReg) := v[r.toNat]!
  match i with
  | .adds d n m | .subs d n m =>
    let (w, f) := arithmetic f (get n) (get m) (match i with | .subs .. => true | _ => false)
    return putFlags (v.set! d.toNat w) f
  | .movs d imm =>
    let w := imm.setWidth 32
    return putFlags (v.set! d.toNat w) (nz f w)
  | .ands d m =>
    let w := get d &&& get m
    return putFlags (v.set! d.toNat w) (nz f w)
  | .eors d m =>
    let w := get d ^^^ get m
    return putFlags (v.set! d.toNat w) (nz f w)
  | .orrs d m =>
    let w := get d ||| get m
    return putFlags (v.set! d.toNat w) (nz f w)
  | .bics d m =>
    let w := get d &&& ~~~(get m)
    return putFlags (v.set! d.toNat w) (nz f w)
  | .mvns d m =>
    let w := ~~~(get m)
    return putFlags (v.set! d.toNat w) (nz f w)
  | .lsls d m =>
    let (w, f) := shift .left f (get d) (registerAmount (get m))
    return putFlags (v.set! d.toNat w) f
  | .lsrs d m =>
    let (w, f) := shift .right f (get d) (registerAmount (get m))
    return putFlags (v.set! d.toNat w) f
  | .asrs d m =>
    let (w, f) := shift .signed f (get d) (registerAmount (get m))
    return putFlags (v.set! d.toNat w) f
  | .rors d m =>
    let (w, f) := shift .rotate f (get d) (registerAmount (get m))
    return putFlags (v.set! d.toNat w) f
  | .adcs d m =>
    let (w, f) := addWithCarry f (get d) (get m)
    return putFlags (v.set! d.toNat w) f
  | .sbcs d m =>
    let (w, f) := addWithCarry f (get d) (~~~(get m))
    return putFlags (v.set! d.toNat w) f
  | .bytes op d m => return v.set! d.toNat (op.eval (get m))
  | .addsConst d n imm | .subsConst d n imm =>
    let (w, f) := arithmetic f (get n) (imm.setWidth 32) (match i with | .subsConst .. => true | _ => false)
    return putFlags (v.set! d.toNat w) f
  | .rsbs d n =>
    let (w, f) := arithmetic f 0#32 (get n) true
    return putFlags (v.set! d.toNat w) f
  | .lslsConst d m n =>
    let (w, f) := shift .left f (get m) n.toNat
    return putFlags (v.set! d.toNat w) f
  | .lsrsConst d m n =>
    let (w, f) := shift .right f (get m) (rightAmount n)
    return putFlags (v.set! d.toNat w) f
  | .asrsConst d m n =>
    let (w, f) := shift .signed f (get m) (rightAmount n)
    return putFlags (v.set! d.toNat w) f
  | .cmpConst n i => return putFlags v (arithmetic f (get n) (i.setWidth 32) true).2
  | .cmp n m => return putFlags v (arithmetic f v[n.val]! v[m.val]! true).2
  | .cmn n m => return putFlags v (arithmetic f (get n) (get m) false).2
  | .tst n m => return putFlags v (nz f (get n &&& get m))
  | .mov d m => return v.set! d.val (put (state v).regs d v[m.val]! d)
  | .add d m => return v.set! d.val (put (state v).regs d (v[d.val]! + v[m.val]!) d)
  | .nop | .ldrPc .. | .branch .. | .jump .. | .bx .. => return v

private def step (v : Values) : Op → Values
  | .plain i => calculate v i
  | .load t w => v.set! t.toNat w

/-- What a halfword of the code does. Decoded once, with the place that a branch leads to. -/
private inductive Prepared
  | op (o : Op)
  | branch (c : Condition) (target : Option Nat)
  | jump (target : Option Nat)
  | ret (m : Reg)
  /-- the model does not cover it -/
  | stop
  deriving Inhabited

private def prepare (code : List (BitVec 16)) (aligned : Bool) : Array Prepared :=
  (code.zipIdx.map fun (w, index) => match decode w with
    | none => .stop
    | some (.bx m) => .ret m
    | some (.branch c offset) => .branch c (target code index offset.toInt)
    | some (.jump offset) => .jump (target code index offset.toInt)
    | some (.ldrPc t offset) =>
      match (if aligned then literal code index offset else none) with
      | some w => .op (.load t w)
      | none => .stop
    | some i => .op (.plain i)).toArray

/-- What comes before the first return, and the register that it returns through, if there is no branch before it. -/
private def straightTo : List Prepared → Option (List Op × Reg)
  | .op o :: rest => (straightTo rest).map fun (ops, m) => (o :: ops, m)
  | .ret m :: _ => some ([], m)
  | _ => none

/-- One side of a claim, prepared for many runs. -/
private structure Side where
  code : Array Prepared
  straight : Option (List Op × Reg)
  /-- the instructions that some way through the code gets to -/
  reachable : List Prepared

private def Side.of (code : List (BitVec 16)) (aligned : Bool) : Side :=
  let prepared := prepare code aligned
  let reached := Show.armReached code
  { code := prepared, straight := straightTo prepared.toList
    reachable := prepared.toList.zipIdx.filterMap fun (p, i) => if reached[i]? == some true then some p else none }

/-- How a run ends: with these registers and flags, at a return through this register, after so many steps. -/
private abbrev End := Option (Values × Reg × Nat)

/-- Runs code with branches. In `seen` it marks the places of the instructions that it gets to, as far as the array
goes. `note` is called with what each calculation makes of the registers. -/
@[specialize] private def runWith {α : Type} (note : α → Values → α) (start : α) (code : Array Prepared) (limit : Nat)
    (input : Values) (seen : Array Bool) : End × α × Array Bool := Id.run do
  let mut seen := seen
  let mut noted := start
  let mut v := input
  let mut index := 0
  for count in [:limit] do
    seen := seen.setIfInBounds index true
    match code[index]? with
    | none | some .stop => return (none, noted, seen)
    | some (.ret m) => return (some (v, m, count + 1), noted, seen)
    | some (.op o) =>
      v := step v o
      noted := note noted v
      index := index + 1
    | some (.branch c target) =>
      if c.holds (flags v) then
        match target with
        | some place => index := place
        | none => return (none, noted, seen)
      else index := index + 1
    | some (.jump target) =>
      match target with
      | some place => index := place
      | none => return (none, noted, seen)
  return (none, noted, seen)

/-- Runs one side. The limit is only for code with branches. Of code without them only the first place is marked in
`seen`, and `Side.reached` adds the others. -/
private def Side.run (side : Side) (limit : Nat) (v : Values) (seen : Array Bool := #[]) : End × Array Bool :=
  match side.straight with
  | some (ops, m) => (some (ops.foldl step v, m, ops.length + 1), seen.setIfInBounds 0 true)
  | none =>
    let (ended, _, seen) := runWith (fun _ _ => ()) () side.code limit v seen
    (ended, seen)

/-- What runs got to, from what `Side.run` marked. -/
private def Side.reached (side : Side) (seen : Array Bool) : Array Bool :=
  match side.straight with
  | some (ops, _) => if seen[0]? = some true then seen.mapIdx fun i _ => decide (i ≤ ops.length) else seen
  | none => seen

private def question (c : Armv6M.Claim) (left right : Side) (start : Values) : Search.Question :=
  let straight := left.straight.isSome && right.straight.isSome
  let outcome (limit : Nat) (v : Values) (reached : Search.Reached) : Search.Outcome × Search.Reached := Id.run do
    -- a processor holds only multiples of four in `sp`, so other values show nothing
    if v[13]!.toNat % 4 != 0 || !(List.range 4).all (fun i => v[i + 15]!.toNat < 2) ||
        !c.assume.all (fun cond => decide (cond.Holds (state v))) then return (.nothing, reached)
    let (seenLeft, seenRight) := reached
    let (endLeft, seenLeft) := left.run limit v seenLeft
    let some (a, m, stepsLeft) := endLeft | return (.late, (seenLeft, seenRight))
    let (endRight, seenRight) := right.run limit v seenRight
    let some (b, n, stepsRight) := endRight | return (.late, (seenLeft, seenRight))
    let reached := (seenLeft, seenRight)
    -- a return needs an odd address, and both sides have to return to the same place
    if !a[m.val]!.getLsbD 0 || !b[n.val]!.getLsbD 0 then return (.nothing, reached)
    if a[m.val]! == b[n.val]! && (List.finRange 15).all (fun r => r ∈ c.mayDiffer || a[r.val]! == b[r.val]!) &&
        (!c.compareFlags || flags a == flags b) then
      return (if straight then .same 0 0 else .same stepsLeft stepsRight, reached)
    return (.difference, reached)
  let steps (limit : Nat) (v : Values) : Option Nat := do
    let (_, _, m) ← (left.run limit v).1
    let (_, _, n) ← (right.run limit v).1
    return max m n
  let reachable := left.reachable ++ right.reachable
  let ops := reachable.filterMap fun | .op o => some o | _ => none
  let fixed := c.assume.filterMap fun | .eq r _ => some r.val | _ => none
  let bound (i : Nat) := c.assume.foldl (init := 2 ^ 32) fun n cond => match cond with
    | .below r w => if r.val == i then min n w.toNat else n
    | _ => n
  let high := (ops.flatMap fun
    | .plain (.cmp n m) | .plain (.mov n m) | .plain (.add n m) => [n.val, m.val].filter (· ≥ 8)
    | _ => []) ++ reachable.filterMap fun
    | .ret m => if 8 ≤ m.val && m.val != 14 then some m.val else none
    | _ => none
  -- C counts from the start if an instruction adds it, even when the flags are not compared, and a branch can
  -- depend on every flag
  let carry := ops.any fun
    | .plain (.adcs ..) | .plain (.sbcs ..) => true
    | _ => false
  let branches := reachable.any (· matches .branch ..)
  let sources := (List.range 8 ++ high ++
    if c.compareFlags || branches then [15,16,17,18] else if carry then [17] else []).eraseDups
  let constants := ops.filterMap fun
    | .plain (.movs _ w) | .plain (.addsConst _ _ w) | .plain (.subsConst _ _ w) | .plain (.cmpConst _ w) =>
      some (w.setWidth 32)
    | .load _ w => some w
    | _ => none
  let limits := c.assume.filterMap fun | .eq _ w | .below _ w => some w | _ => none
  -- in code with branches also what the first steps from the start compute, such as the limit of a loop
  let computed := if straight then [] else [left, right].flatMap fun side =>
    (runWith (fun seen v => (v.extract 0 13).toList ++ seen) [] side.code quickSteps start #[]).2.1.eraseDups
  let powers := (List.range 32).map (1#32 <<< ·)
  { candidates := ([0#32, 0xaaaaaaaa#32, 0x55555555#32] ++ powers ++ constants ++ limits ++ computed).flatMap
      (fun w => [w, w + 1, w - 1, -w, -(w + 1), -(w - 1)]) |>.eraseDups
    sources := sources
    ranges := (sources.filter (· ∉ fixed)).map fun i => (i, if i ≥ 15 then 2 else bound i)
    multipleOf := fun i => if i = 13 then 4 else 1
    outcome := outcome
    blank := (.replicate c.left.length false, .replicate c.right.length false)
    steps := steps
    straight := straight }

private def questionOf (c : Armv6M.Claim) (start : Values) : Search.Question :=
  question c (.of c.left c.align) (.of c.right c.align) start

/-- The most steps that a run gets. Code without branches gets as many as it is long. -/
def stepLimit (c : Armv6M.Claim) : Nat :=
  [searchStepLimit, c.left.length, c.right.length].foldl max 0

/-- Check one input with the search's decoded runner. -/
def showsFast (c : Armv6M.Claim) (v : Values) : Bool :=
  ((questionOf c v).outcome (stepLimit c) v (#[], #[])).1 matches .difference

/-- Search only when some starting state can count. -/
def find (c : Armv6M.Claim) (milliseconds : Nat) : IO (Search.Trials Search.Values) := do
  let some start := startOf c | return {}
  let left := Side.of c.left c.align
  let right := Side.of c.right c.align
  let t ← (question c left right start).find start milliseconds
  return { t with reached := (left.reached t.reached.1, right.reached t.reached.2) }

/-- Smaller values that show a difference as well, or `none` if this input does not show one. -/
def simplify (c : Armv6M.Claim) (v : Values) : Option Values :=
  (questionOf c v).simplify v

/-- What the runs without a difference came to, for people. -/
def text (t : Search.Trials Search.Values) : String :=
  let late := if t.late = 0 then "" else s!", and in {t.late} a side did not return within {searchStepLimit} " ++
    "steps or got to something that the model does not cover"
  s!"In {t.same} trial runs both sides gave the same results{late}."

/-- The first instruction that some way through the code gets to and that ends the run without a return, and why. -/
def notCovered (side : String) (code : List (BitVec 16)) (aligned : Bool) : Option String :=
  let reached := Show.armReached code
  code.zipIdx.findSome? fun (w, index) => do
    unless reached[index]? == some true do none
    let which := s!"instruction {index + 1} of the {side} code, {w.toHex}"
    match decode w with
    | none => some s!"the model does not cover {which}"
    | some (.ldrPc _ offset) =>
      if !aligned then some <| s!"{which}, loads a word behind the code, and the claim does not say that the code " ++
        "starts at a multiple of four. Add \"align\": 4 to the claim only if both functions really start at " ++
        "a multiple of four."
      else if (literal code index offset).isNone then some s!"{which}, loads a word that is not in the listed code"
      else none
    | _ => none

/-- Whether some way through the code gets to a return, with only what the model covers before it. -/
private def canReturn (code : List (BitVec 16)) (aligned : Bool) : Bool := Id.run do
  let prepared := prepare code aligned
  let mut seen := Array.replicate code.length false
  let mut waiting := [0]
  while !waiting.isEmpty do
    let index := waiting.head!
    waiting := waiting.tail!
    if seen[index]? == some false then
      seen := seen.set! index true
      match prepared[index]! with
      | .ret _ => return true
      | .op _ => waiting := (index + 1) :: waiting
      | .branch _ target => waiting := (index + 1) :: (target.toList ++ waiting)
      | .jump target => waiting := target.toList ++ waiting
      | .stop => pure ()
  return false

/-- The first branch that some way through the code gets to: one that leads nowhere, if there is one. -/
private def branchReached (code : List (BitVec 16)) : Option (Nat × BitVec 16) :=
  let reached := Show.armReached code
  let branches := code.zipIdx.filterMap fun (w, index) => do
    unless reached[index]? == some true do none
    match decode w with
    | some (.branch _ offset) => some (index, w, target code index offset.toInt)
    | some (.jump offset) => some (index, w, target code index offset.toInt)
    | _ => none
  (branches.find? (·.2.2.isNone) <|> branches.head?).map fun (index, w, _) => (index, w)

/-- Why this code never returns, as far as the model goes, if that is so. -/
private def codeObstacle (side : String) (code : List (BitVec 16)) (aligned : Bool) : Option String :=
  if canReturn code aligned then none
  else notCovered side code aligned <|>
    match branchReached code with
    | some (index, w) => some <| s!"the {side} code does not get to a `bx`. Its instruction {index + 1}, " ++
        s!"{w.toHex}, is `{Show.armWord w}`{Show.armTarget code index w}."
    | none => some s!"the {side} code does not end with `bx lr`"

/-- A condition in the words of `matchmark show`. -/
def conditionText : Armv6M.Cond → String
  | .eq r v => s!"{ClaimFile.armRegName r} = 0x{v.toHex}"
  | .below r v => s!"{ClaimFile.armRegName r} below 0x{v.toHex} (unsigned)"
  | .bit r i v => s!"bit {i.val} of {ClaimFile.armRegName r} = {if v then 1 else 0}"
  | .flag f v => s!"flag {ClaimFile.armFlagName f} = {if v then 1 else 0}"

/-- Why the search cannot return a verdict for this claim. -/
def obstacle (c : Armv6M.Claim) : Option String :=
  codeObstacle "left" c.left c.align <|> codeObstacle "right" c.right c.align <|>
    if contradictory c.assume then
      some <| contradictionText ((needed contradictory c.assume).map conditionText)
    else if (startOf c).isSome then none
    else some "no input with an odd `lr` meets the conditions"

/-- Source for the state that the proof checks. -/
def Input.source (i : Input) : String :=
  let regs := String.join (i.1.map fun (r, w) =>
    s!"if i = {Challenge.armReg r} then {Challenge.word w} else ")
  s!"⟨(fun i => {regs}0#32), ⟨{i.2.n}, {i.2.z}, {i.2.c}, {i.2.v}⟩⟩"

/-- Compile a proof for an input that the model itself confirms. -/
def prove (w : Workshop) (c : Armv6M.Claim) (v : Values) (seconds : Nat) :
    IO (Except String System.FilePath) := do
  let some steps := (questionOf c v).steps (stepLimit c) v
    | return .error s!"a side does not return within {stepLimit c} steps"
  unless armShows c (state v) steps do return .error "this input does not show a difference"
  let i := input v
  w.try (seconds := seconds) {
    verdict := .different
    imports := ["Matchmark.Prove.ArmRun"]
    proof := s!"  exact Matchmark.Prove.armDifferent_of_shows (s := {i.source}) (n := {steps}) (by decide +kernel)" }

end Matchmark.Prove.ArmDifferent
