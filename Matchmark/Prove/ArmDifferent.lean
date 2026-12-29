/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Search
import Matchmark.Prove.ArmRun
import Matchmark.Prove.Workshop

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

/-- Whether the code writes `lr`, so that it can return even if `lr` is even at the start. -/
def writesLr (c : Armv6M.Claim) : Bool :=
  (c.left ++ c.right).any fun w => match decode w with
    | some (.mov d _) | some (.add d _) => d.val == 14
    | _ => false

/-- An input meeting all conditions. Unless `even` allows it, `lr` is odd, so that `bx lr` returns. -/
def meeting (conditions : List Armv6M.Cond) (even : Bool := false) : Option Values := Id.run do
  let mut v : Values := (Array.replicate 19 0#32).set! 14 1
  for cond in conditions do
    match cond with
    | .eq r w => v := v.set! r.val w
    | .bit r bit true => v := v.set! r.val (v[r.val]! ||| (1#32 <<< bit.val))
    | .flag f true => v := v.set! (flagIndex f) 1
    | _ => pure ()
  let s := state v
  if (!even && !(v[14]!).getLsbD 0) || !conditions.all (fun c => decide (c.Holds s)) then return none
  return some v

private def step (v : Values) (i : Instr) : Values := Id.run do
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
  | .nop | .bxLr => return v

/-- Decodes the instructions up to the first return. -/
private def prepare : List (BitVec 16) → Option (List Instr)
  | [] => none
  | w :: rest => match decode w with
    | none => none
    | some .bxLr => some []
    | some i => (prepare rest).map (i :: ·)

/-- Runs decoded calculations over a register and flag array. -/
def run (code : List Instr) (v : Values) : Values := code.foldl step v

private def question (c : Armv6M.Claim) (left right : List Instr) (_start : Values) : Search.Question :=
  -- a processor holds only multiples of four in `sp`, so other values show nothing
  let compare (v : Values) : Search.Outcome := Id.run do
    if v[13]!.toNat % 4 != 0 || !(List.range 4).all (fun i => v[i + 15]!.toNat < 2) ||
        !c.assume.all (fun cond => decide (cond.Holds (state v))) then return .nothing
    let a := run left v
    let b := run right v
    -- `bx lr` returns only to an odd `lr`, and both sides have to return to the same place
    if !a[14]!.getLsbD 0 || !b[14]!.getLsbD 0 then return .nothing
    if a[14]! == b[14]! && (List.finRange 15).all (fun r => r ∈ c.mayDiffer || a[r.val]! == b[r.val]!) &&
        (!c.compareFlags || flags a == flags b) then return .same 0 0
    return .difference
  -- the code has no branches, so a run gets to everything up to the first return: `find` adds that
  let outcome (_ : Nat) (v : Values) (reached : Search.Reached) : Search.Outcome × Search.Reached :=
    match compare v with
    | .nothing => (.nothing, reached)
    | result => (result, (reached.1.setIfInBounds 0 true, reached.2.setIfInBounds 0 true))
  let fixed := c.assume.filterMap fun | .eq r _ => some r.val | _ => none
  let bound (i : Nat) := c.assume.foldl (init := 2 ^ 32) fun n cond => match cond with
    | .below r w => if r.val == i then min n w.toNat else n
    | _ => n
  let high := (left ++ right).flatMap fun
    | .cmp n m | .mov n m | .add n m => [n.val, m.val].filter (· ≥ 8)
    | _ => []
  -- C counts from the start if an instruction adds it, even when the flags are not compared
  let carry := (left ++ right).any fun
    | .adcs .. | .sbcs .. => true
    | _ => false
  let sources := (List.range 8 ++ high ++
    if c.compareFlags then [15,16,17,18] else if carry then [17] else []).eraseDups
  let constants := (left ++ right).filterMap fun
    | .movs _ w | .addsConst _ _ w | .subsConst _ _ w | .cmpConst _ w => some (w.setWidth 32)
    | _ => none
  let limits := c.assume.filterMap fun | .eq _ w | .below _ w => some w | _ => none
  let powers := (List.range 32).map (1#32 <<< ·)
  { candidates := ([0#32, 0xaaaaaaaa#32, 0x55555555#32] ++ powers ++ constants ++ limits).flatMap
      (fun w => [w, w + 1, w - 1, -w, -(w + 1), -(w - 1)]) |>.eraseDups
    sources := sources
    ranges := (sources.filter (· ∉ fixed)).map fun i => (i, if i ≥ 15 then 2 else bound i)
    multipleOf := fun i => if i = 13 then 4 else 1
    outcome := outcome
    blank := (.replicate c.left.length false, .replicate c.right.length false)
    steps := fun _ _ => some (max (left.length + 1) (right.length + 1))
    straight := true }

/-- Check one input with the search's decoded runner. -/
def showsFast (c : Armv6M.Claim) (v : Values) : Bool :=
  match prepare c.left, prepare c.right with
  | some left, some right => (((question c left right v).outcome 0 v (#[], #[])).1 matches .difference)
  | _, _ => false

/-- Search only when both sides return and some starting state can count. -/
def find (c : Armv6M.Claim) (milliseconds : Nat) : IO (Search.Trials Search.Values) := do
  let some start := meeting c.assume (writesLr c) | return {}
  let some left := prepare c.left | return {}
  let some right := prepare c.right | return {}
  let t ← (question c left right start).find start milliseconds
  let upTo (code : List Instr) (seen : Array Bool) :=
    if seen[0]? = some true then seen.mapIdx fun i _ => decide (i ≤ code.length) else seen
  return { t with reached := (upTo left t.reached.1, upTo right t.reached.2) }

/-- Smaller values that show a difference as well, or `none` if this input does not show one. -/
def simplify (c : Armv6M.Claim) (v : Values) : Option Values := do
  (question c (← prepare c.left) (← prepare c.right) v).simplify v

/-- Why this code never returns, as far as the model goes, if that is so. -/
private def codeObstacle (side : String) (code : List (BitVec 16)) : Option String :=
  match code.zipIdx.find? fun (w, _) => decode w matches none | some .bxLr with
  | none => some s!"the {side} code does not end with `bx lr`"
  | some (w, index) =>
    if (decode w).isSome then none else
      some s!"the model does not cover instruction {index + 1} of the {side} code, {w.toHex}"

/-- Why the search cannot return a verdict for this claim. -/
def obstacle (c : Armv6M.Claim) : Option String :=
  codeObstacle "left" c.left <|> codeObstacle "right" c.right <|>
    if (meeting c.assume (writesLr c)).isSome then none
    else if writesLr c then some "no input meets the conditions"
    else some "no input with an odd `lr` meets the conditions"

/-- Source for the state that the proof checks. -/
def Input.source (i : Input) : String :=
  let regs := String.join (i.1.map fun (r, w) =>
    s!"if i = {Challenge.armReg r} then {Challenge.word w} else ")
  s!"⟨(fun i => {regs}0#32), ⟨{i.2.n}, {i.2.z}, {i.2.c}, {i.2.v}⟩⟩"

/-- Compile a proof for an input that the model itself confirms. -/
def prove (w : Workshop) (c : Armv6M.Claim) (v : Values) (seconds : Nat) :
    IO (Except String System.FilePath) := do
  let steps := max c.left.length c.right.length
  unless armShows c (state v) steps do return .error "this input does not show a difference"
  let i := input v
  w.try (seconds := seconds) {
    verdict := .different
    imports := ["Matchmark.Prove.ArmRun"]
    proof := s!"  exact Matchmark.Prove.armDifferent_of_shows (s := {i.source}) (n := {steps}) (by decide +kernel)" }

end Matchmark.Prove.ArmDifferent
