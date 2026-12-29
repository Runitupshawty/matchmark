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

private def f : Function :=
  { name := "f", left := 0x1000#32, right := 0x2000#32, args := [], results := [], stack := 64 }

private def g : Function :=
  { name := "g", left := 0x3000#32, right := 0x4000#32, args := [], results := [], stack := 32 }

private def claim (left right : List Word) : Calls.Claim := ⟨f, [⟨0x1000#32, left⟩], [⟨0x2000#32, right⟩], [g]⟩

private def start : State :=
  ⟨fun i => if i = 1#5 then 0x100#32 else if i = 2#5 then 0x7f00#32 else 0#32, fun _ => 0#8⟩

/-- `g();` -/
private def callsG : List Word :=
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]

def suite : Suite where
  name := "runs with calls"
  run _ := return .all [
    check "a call that is left out is a difference" (CallRuns.differ (claim callsG [0x00008067#32]) start 5#32),
    check "the same call is none" (!CallRuns.differ (claim callsG callsG) start 5#32)]

end Tests.CallRuns
