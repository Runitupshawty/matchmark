/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# Reading and writing claim files

A claim file is how people write down what Matchmark should compare. A mistake in reading it would
put a proof behind the wrong question, so this file is trusted.
-/

set_option autoImplicit false

namespace Matchmark.ClaimFile

open System (FilePath)

/-- Reads a claim file. An error says what is wrong and where. -/
def load (_path : FilePath) : IO Claim :=
  throw <| IO.userError "reading claim files is not written yet"

/-- The same claim as a claim file with every instruction word and register spelled out. -/
def render (_claim : Claim) : String :=
  "writing claim files is not written yet"

end Matchmark.ClaimFile
