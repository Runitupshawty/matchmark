/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Certificate
import Matchmark.Prove
import Matchmark.Show

set_option autoImplicit false

namespace Matchmark.Cli

open Lean System

abbrev Search := Claim → FilePath → Nat → IO Prove.Proposal

structure Options where
  json : Bool := false
  seconds : Nat := 60
  certificate : Option FilePath := none
  claim : Option FilePath := none

private def options : List String → Options → Except String Options
  | [], opts => .ok opts
  | "--json" :: rest, opts => options rest { opts with json := true }
  | "--seconds" :: n :: rest, opts =>
    match n.toNat? with
    | some seconds => options rest { opts with seconds }
    | none => .error "--seconds needs a nonnegative number"
  | "--certificate" :: path :: rest, opts => options rest { opts with certificate := some path }
  | "--claim" :: path :: rest, opts => options rest { opts with claim := some path }
  | arg :: _, _ => .error s!"unknown or incomplete option: {arg}"

private def answer (json : Bool) (status detail : String) (code : UInt32) : IO UInt32 := do
  if json then IO.println <| (Json.mkObj [("status", toJson status), ("detail", toJson detail)]).compress
  else IO.println s!"{status}\n{detail}"
  return code

private def outcome (o : Judge.Outcome) : String :=
  match o with
  | .accepted cs => ", ".intercalate cs
  | .rejected reason | .notJudged reason => reason

private def witness (claim : Claim) (input : Prove.Input) : String := Id.run do
  let regs := input.regs
  unless claim.assume.all (fun c => decide (c.Holds regs)) do return "No input can be shown."
  let some left := RV32.run claim.left regs | return "No input can be shown."
  let some right := RV32.run claim.right regs | return "No input can be shown."
  let differences := (List.range 32).filterMap fun i =>
    let r : RV32.Reg := BitVec.ofNat 5 i
    if r ∈ claim.mayDiffer || RV32.read left.regs r == RV32.read right.regs r then none
    else some s!"x{i}: {RV32.read left.regs r |>.toHex} / {RV32.read right.regs r |>.toHex}"
  if left.target == right.target && differences.isEmpty then return "No input can be shown."
  return s!"Input: {repr input}\nTargets: {left.target.toHex} / {right.target.toHex}\n{", ".intercalate differences}"

private def compare (path : FilePath) (opts : Options) (search : Search) : IO UInt32 := do
  let c ← ClaimFile.load path
  IO.FS.withTempDir fun dir => do
    let proposal ← search c dir opts.seconds
    let (verdict, proof, input) ← match proposal with
      | .none reason => return ← answer opts.json "unknown" reason 2
      | .equivalent proof => pure (Verdict.equivalent, proof, none)
      | .different input proof => pure (Verdict.different, proof, some input)
    let judged ← Judge.judge c verdict proof 60
    match judged with
    | .rejected reason => answer opts.json "unknown" reason 2
    | .notJudged reason => answer opts.json "error" reason 3
    | .accepted checkers => do
      if let some dir := opts.certificate then Certificate.write dir c verdict proof checkers input
      let detail := Show.claim c ++ "\nAccepted by: " ++ outcome judged ++
        (match input with | some i => "\n" ++ witness c i | none => "")
      answer opts.json (Certificate.verdictName verdict) detail
        (if verdict == .equivalent then 0 else 1)

private def recheck (dir : FilePath) (opts : Options) : IO UInt32 := do
  let (claim, verdict, proof) ← Certificate.read dir
  if let some path := opts.claim then
    let expected ← ClaimFile.load path
    if claim != expected then return ← answer opts.json "rejected" "the claim does not match" 1
  let judged ← Judge.judge claim verdict proof 60
  match judged with
  | .accepted _ => answer opts.json "confirmed" (Certificate.verdictName verdict ++ "\n" ++ Show.claim claim) 0
  | .rejected reason => answer opts.json "rejected" reason 1
  | .notJudged reason => answer opts.json "error" reason 3

def run (args : List String) (search : Search := Prove.propose) : IO UInt32 := do
  let json := args.contains "--json"
  try
    match args with
    | ["--version"] => IO.println "matchmark 0.1.0"; return 0
    | ["--help"] =>
      IO.println "matchmark compare CLAIM [--certificate DIR] [--seconds N] [--json]\nmatchmark recheck DIR [--claim FILE] [--json]\nmatchmark show CLAIM"
      return 0
    | ["show", path] => IO.println (Show.claim (← ClaimFile.load path)); return 0
    | command :: path :: rest =>
      match options rest {} with
      | .error reason => answer json "error" reason 3
      | .ok opts =>
        if command == "compare" && opts.claim.isNone then compare path opts search
        else if command == "recheck" && opts.certificate.isNone && opts.seconds == 60 then recheck path opts
        else answer json "error" "wrong command or options" 3
    | _ => answer json "error" "wrong arguments; use --help" 3
  catch e => answer json "error" s!"{e}" 3

end Matchmark.Cli
