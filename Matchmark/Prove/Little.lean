/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.ArmDifferent

/-!
# What an `equivalent` says little about

The instructions that no trial run got to, and whether either side writes anything that is compared. Nothing
here is trusted, and no verdict depends on it.
-/

set_option autoImplicit false

namespace Matchmark.Prove

/-- What to say below `equivalent`. Instructions are counted from 1. -/
structure Little where
  /-- the instructions of the left code that no trial run got to -/
  left : List Nat := []
  /-- the same for the right code -/
  right : List Nat := []
  /-- neither side writes anything that is compared -/
  nothingWritten : Bool := false

/-- Whether a byte that the code stores to can be one that is compared, going by the parts of the claim alone. -/
private def storeCounts (c : Claim) : Bool :=
  c.memory.any fun part => part.access == .write || part.access == .read && c.memory.any fun scratch =>
    scratch.access == .scratch &&
      !c.assume.contains (.apart part scratch) && !c.assume.contains (.apart scratch part) &&
      !(part.reg == scratch.reg && part.size ≤ (scratch.offset - part.offset).toNat &&
        scratch.size ≤ (part.offset - scratch.offset).toNat)

private def writesRv (c : Claim) : Bool :=
  ((Fast.Side.of c.left).reachable ++ (Fast.Side.of c.right).reachable).any fun
    | .store .. => storeCounts c
    | i =>
      let reg := Fast.written i
      -- the return address is compared even if `ra` may differ
      reg == 1#5 || reg != 0#5 && !c.mayDiffer.contains reg

private def writesArm (c : Armv6M.Claim) : Bool :=
  let upToReturn (code : List (BitVec 16)) := (code.map Armv6M.decode).takeWhile (· != some .bxLr)
  (upToReturn c.left ++ upToReturn c.right).filterMap id |>.any fun i =>
    let (register, flags) : Option Nat × Bool := match i with
      | .bytes _ d _ => (some d.toNat, false)
      | .ldrPc t _ => (some t.toNat, false)
      | .cmpConst .. | .cmp .. | .cmn .. | .tst .. => (none, true)
      | .bxLr | .nop => (none, false)
      | .mov d _ | .add d _ => (some d.val, false)
      | .adds d .. | .subs d .. | .movs d _ | .ands d _ | .eors d _ | .orrs d _ | .bics d _ | .mvns d _
      | .lsls d _ | .lsrs d _ | .asrs d _ | .rors d _ | .adcs d _ | .sbcs d _ | .addsConst d .. | .subsConst d ..
      | .rsbs d _ | .lslsConst d .. | .lsrsConst d .. | .asrsConst d .. => (some d.toNat, true)
    flags && c.compareFlags ||
      -- the return address is compared even if `lr` may differ
      register.any fun r => r == 14 || !c.mayDiffer.any (·.val == r)

/-- Whether neither side writes anything that is compared. -/
def writesNothing : Challenge.AnyClaim → Bool
  | .rv32 c => !writesRv c
  | .armv6m c => !writesArm c
  -- the called functions may write anything
  | .calls _ => false

/-- The places, from 1, that are not marked. Those in `data` hold no instructions and are left out. -/
private def missed (length : Nat) (reached : Array Bool) (data : List Nat := []) : List Nat :=
  (List.range length).filterMap fun i => if reached.getD i false || data.contains i then none else some (i + 1)

/--
The places behind the code that hold no instructions: the words that `ldr` instructions before the first return
load, and a halfword of padding (`0000`, `nop` or `mov r8, r8`) that puts the first of them at a multiple of four.
-/
private def loaded (code : List (BitVec 16)) : List Nat :=
  let upToReturn := (code.map Armv6M.decode).takeWhile (· != some .bxLr)
  let words := upToReturn.zipIdx.flatMap fun
    | (some (.ldrPc _ offset), i) =>
      let first := (2 * i + 4) / 4 * 2 + 2 * offset.toNat
      [first, first + 1]
    | _ => []
  match words.min? with
  | some first =>
    let before := first - 1
    let padding := before % 2 == 1 && upToReturn.length < before &&
      [0x0000#16, 0xbf00#16, 0x46c0#16].contains (code.getD before 0xffff#16)
    if padding then before :: words else words
  | none => []

/--
What to say about a claim that is proved. `reached` is what the trial runs of the search got to. Without it,
as for a kept proof, a short round of trial runs is made here.
-/
def little (claim : Challenge.AnyClaim) (reached : Option Search.Reached) : IO Little := do
  -- no search is about calls
  if claim matches .calls _ then return {}
  let reached ← match reached with
    | some reached => pure reached
    | none => match claim with
      | .rv32 c => pure (← Different.find c 1000).reached
      | .armv6m c => pure (← ArmDifferent.find c 1000).reached
      | .calls _ => pure (#[], #[])
  let (left, right) := match claim with
    | .rv32 c => (missed c.left.length reached.1, missed c.right.length reached.2)
    | .armv6m c => (missed c.left.length reached.1 (loaded c.left), missed c.right.length reached.2 (loaded c.right))
    | .calls _ => ([], [])
  return { left, right, nothingWritten := writesNothing claim }

end Matchmark.Prove
