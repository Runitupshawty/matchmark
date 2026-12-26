/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop

/-! # Looking for an input on which the two pieces of code disagree -/
set_option autoImplicit false
namespace Matchmark.Prove.Different
open System (FilePath)
open RV32

private def execute (code : List Instr) (input : Array Word) : Array Word := Id.run do
  let mut r := input
  for i in code do
    let get (n : Reg) := if n == 0 then 0 else r[n.toNat]!
    match i with
    | .reg op d a b => if d != 0 then r := r.set! d.toNat (op.eval (get a) (get b))
    | .imm op d a v => if d != 0 then r := r.set! d.toNat (op.eval (get a) v)
    | .lui d v => if d != 0 then r := r.set! d.toNat v
    | .ret => pure ()
  return r

private def allowed (c : Claim) (r : Array Word) : Bool :=
  c.assume.all fun cond => match cond with
    | .eq i v => (if i == 0 then 0 else r[i.toNat]!) == v
    | .below i v => (if i == 0 then 0 else r[i.toNat]!).toNat < v.toNat

/-- The return address counts even when register one is allowed to differ. -/
private def difference (c : Claim) (l r : List Instr) (input : Array Word) : Option (Option Reg) := Id.run do
  let a := execute l input
  let b := execute r input
  if (a[1]! &&& 0xfffffffe#32) != (b[1]! &&& 0xfffffffe#32) then return some none
  for n in [1:32] do
    let i : Reg := BitVec.ofNat 5 n
    if !c.mayDiffer.contains i && a[n]! != b[n]! then return some (some i)
  return none

private def relevant (code : List Instr) : List Reg := Id.run do
  let mut written : List Reg := [0]
  let mut reads := []
  for i in code do
    let (dst, src) := match i with
      | .reg _ d a b => (some d, [a, b])
      | .imm _ d a _ => (some d, [a])
      | .lui d _ => (some d, [])
      | .ret => (none, [1])
    for r in src do
      if !written.contains r && !reads.contains r then reads := reads ++ [r]
    if let some d := dst then written := d :: written
  return reads

-- Trace which incoming registers can affect a compared result.
private def reaching (c : Claim) (code : List Instr) : List Reg := Id.run do
  let mut live := ((List.range 32).map (BitVec.ofNat 5)).filter fun i =>
    i == 1 || !c.mayDiffer.contains i
  for i in code.reverse do
    let (dst, src) := match i with
      | .reg _ d a b => (some d, [a, b])
      | .imm _ d a _ => (some d, [a])
      | .lui d _ => (some d, [])
      | .ret => (none, [])
    if let some d := dst then
      if d != 0 && live.contains d then
        live := (live.filter (· != d) ++ src).eraseDups
  return live

private def values (c : Claim) (code : List Instr) : List Word := Id.run do
  let mut vs : List Word := [0, 1, 2, 0xffffffff#32, 0x80000000#32, 0x7fffffff#32,
    0xaaaaaaaa#32, 0x55555555#32]
  for n in [0:32] do
    let v : Word := BitVec.ofNat 32 (2^n)
    vs := v :: (v - 1) :: (v + 1) :: vs
  let mut last : Option (Reg × Word) := none
  for i in code do
    match i with
    | .lui d v =>
      vs := v :: (v - 1) :: (v + 1) :: vs
      last := some (d, v)
    | .imm .add d s v =>
      vs := v :: (v - 1) :: (v + 1) :: vs
      if let some (prev, base) := last then
        if prev == s then
          let x := base + v
          vs := x :: (x - 1) :: (x + 1) :: vs
      last := none
      let _ := d
    | .imm _ _ _ v =>
      vs := v :: (v - 1) :: (v + 1) :: vs
      last := none
    | _ => last := none
  for cond in c.assume do
    let v := match cond with | .eq _ v => v | .below _ v => v
    vs := v :: (v - 1) :: (v + 1) :: vs
  return vs.eraseDups

private def inputList (a : Array Word) : Input :=
  (List.range 32).filterMap fun n =>
    let v := a[n]!
    if n != 0 && v != 0 then some (BitVec.ofNat 5 n, v) else none

private def draft (input : Input) (whereDiff : Option Reg) : Draft := Id.run do
  let cases := input.map fun (r, v) => s!"if i = {Challenge.reg r} then {Challenge.word v} else "
  let witness := String.join cases ++ "0#32"
  let disagreement := match whereDiff with
    | none => "    have h := agreement.1\n    revert h\n    decide +kernel"
    | some i => s!"    have h := agreement.2 {Challenge.reg i} (by decide +kernel)\n    revert h\n    decide +kernel"
  return { verdict := .different, proof :=
    "  let r : Regs := fun i => " ++ witness ++ "\n" ++
    "  refine ⟨r, (run claim.left r).getD ⟨0, r⟩, (run claim.right r).getD ⟨0, r⟩, ?_, ?_, ?_, ?_⟩\n" ++
    "  · simp [Claim.Allows, claim, Cond.Holds, RV32.read, r]\n" ++
    "  · rfl\n  · rfl\n  · intro agreement\n" ++ disagreement }

/-- Searches concrete inputs and asks Lean to prove any difference it finds. -/
def prove (w : Workshop) (seconds : Nat) : IO (Except String (Input × FilePath)) := do
  let c := w.claim
  let some initial := Input.meeting c.assume | return .error "no input meets the conditions"
  let l := c.left.filterMap decode
  let r := c.right.filterMap decode
  let reads := relevant l ++ relevant r
  let reaches := reaching c l ++ reaching c r
  let regs : List Reg := (reads.filter (reaches.contains ·) ++ c.assume.map (fun (x : Cond) => match x with
    | .eq i _ => i | .below i _ => i)).eraseDups.filter (· != 0)
  let vs := values c (l ++ r)
  let mut base : Array Word := Array.replicate 32 0
  for (i, v) in initial do
    if i != 0 then base := base.set! i.toNat v
  let deadline := (← IO.monoMsNow) + min 10000 (seconds * 250)
  let mut count := 0
  let mut found : Option (Array Word) := none
  if allowed c base && (← IO.monoMsNow) < deadline then
    count := count + 1
    if (difference c l r base).isSome then found := some base
  -- Try values independently, then related pairs, including adjacent values.
  for v in vs do
    if found.isNone && (← IO.monoMsNow) < deadline then
      for i in regs do
        if found.isNone then
          let trial := base.set! i.toNat v
          if allowed c trial then
            count := count + 1
            if (difference c l r trial).isSome then found := some trial
  for v in vs do
    if found.isNone && (← IO.monoMsNow) < deadline then
      for i in regs do
        for j in regs do
          if i != j && found.isNone && (← IO.monoMsNow) < deadline then
            for other in [v, v + 1, v - 1, ~~~v, -v] do
              if found.isNone then
                let trial := (base.set! i.toNat v).set! j.toNat other
                if allowed c trial then
                  count := count + 1
                  if (difference c l r trial).isSome then found := some trial
  let mut seed : UInt64 := 0x123456789abcdef
  while found.isNone && (← IO.monoMsNow) < deadline do
    let mut trial := base
    for i in regs do
      seed := seed ^^^ (seed <<< 13)
      seed := seed ^^^ (seed >>> 7)
      seed := seed ^^^ (seed <<< 17)
      let mut v : Word := BitVec.ofNat 32 seed.toNat
      for cond in c.assume do
        match cond with
        | .below reg bound =>
          if reg == i && bound != 0 then v := BitVec.ofNat 32 (v.toNat % bound.toNat)
        | .eq .. => pure ()
      for cond in c.assume do
        match cond with
        | .eq reg value => if reg == i then v := value
        | .below .. => pure ()
      let candidate := trial.set! i.toNat v
      if allowed c candidate then trial := candidate
    count := count + 1
    if (difference c l r trial).isSome then found := some trial
  let some result := found | return .error s!"no difference on {count} inputs"
  let mut result := result
  for i in regs do
    let candidate := result.set! i.toNat 0
    if allowed c candidate && (difference c l r candidate).isSome then result := candidate
  for i in regs do
    let original := result[i.toNat]!
    let rounded : List Word := (List.range 32).map fun n =>
      original &&& ~~~(BitVec.ofNat 32 (2^n - 1))
    for v in ([1#32, 2#32] ++ rounded.reverse) do
      if v.toNat < result[i.toNat]!.toNat then
        let candidate := result.set! i.toNat v
        if allowed c candidate && (difference c l r candidate).isSome then result := candidate
  let some witness := difference c l r result | return .error "the difference disappeared"
  let input := inputList result
  match ← w.try (draft input witness) (max 1 seconds) with
  | .ok file => return .ok (input, file)
  | .error error => return .error s!"a difference was found but its proof failed: {error}"
end Matchmark.Prove.Different
