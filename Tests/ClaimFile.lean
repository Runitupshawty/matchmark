/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Show
import Tests.Suite

namespace Tests.ClaimFile
open Matchmark RV32

def path : System.FilePath := ".lake/claim-file-test.json"
def binary : System.FilePath := ".lake/claim-file-test.bin"

def readText (s : String) : IO (Except String Claim) := do
  IO.FS.writeFile path s
  try return .ok (← ClaimFile.load path)
  catch e => return .error (toString e)

def errorCheck (label text expected : String) : IO Result := do
  let result ← readText text
  return check label (match result with
    | .error e => (e.splitOn expected).length > 1
    | .ok _ => false)

def base (extra : String) : String :=
  "{\"format\":1,\"processor\":\"rv32i\",\"left\":[],\"right\":[]" ++ extra ++ "}"

def sample : Claim where
  left := [0x00b57533, 0x00008067]
  right := [0x00008067]
  assume := [.below 10 0x80000000, .eq 11 7]
  mayDiffer := [11,12,13,14,15,16,17,5,6,7,28,29,30,31]

def randomClaim (n : Nat) : Claim :=
  let w (i : Nat) : Word := BitVec.ofNat 32 ((n * 1664525 + i * 1013904223) % 4294967296)
  let r (i : Nat) : Reg := BitVec.ofNat 5 (n + i)
  { left := [w 1, w 2], right := [w 3],
    assume := [.eq (r 4) (w 4), .below (r 5) (w 5)], mayDiffer := [r 6, r 7, r 6] }

def suite : Suite where
  name := "claim files"
  run := do
    IO.FS.writeBinFile binary (ByteArray.mk #[0x67, 0x80, 0, 0])
    let loaded ← readText "{\"format\":1,\"processor\":\"rv32i\",\"left\":[\"00b57533\",\"00008067\"],\"right\":\"claim-file-test.bin\",\"assume\":[{\"register\":\"a0\",\"below\":\"0x80000000\"},{\"register\":\"a1\",\"equals\":\"7\"}],\"mayDiffer\":[\"a1-a7\",\"t0-t6\"]}"
    let mut results := [check "example and binary" (match loaded with | .ok c => decide (c = sample) | .error _ => false)]
    for (label, text, expected) in [
      ("format", base ",\"format\":2", "duplicate"),
      ("wrong format", "{\"format\":2}", "format"),
      ("processor", "{\"format\":1,\"processor\":\"other\"}", "processor"),
      ("unknown key", base ",\"surprise\":1", "surprise"),
      ("missing key", "{\"format\":1,\"processor\":\"rv32i\"}", "left"),
      ("escaped duplicate", base ",\"assume\":[{\"register\":\"a0\",\"regist\\u0065r\":\"a1\",\"equals\":\"7\"}]", "duplicate"),
      ("duplicate nested", base ",\"assume\":[{\"register\":\"a0\",\"register\":\"a1\",\"equals\":\"7\"}]", "duplicate"),
      ("type", base ",\"mayDiffer\":7", "mayDiffer"),
      ("word length", "{\"format\":1,\"processor\":\"rv32i\",\"left\":[\"0\"],\"right\":[]}", "eight"),
      ("word digit", "{\"format\":1,\"processor\":\"rv32i\",\"left\":[\"zzzzzzzz\"],\"right\":[]}", "hexadecimal"),
      ("overflow", base ",\"assume\":[{\"register\":\"a0\",\"equals\":\"4294967296\"}]", "32 bits"),
      ("register", base ",\"mayDiffer\":[\"a8\"]", "unknown register"),
      ("range", base ",\"mayDiffer\":[\"a2-t3\"]", "range"),
      ("both conditions", base ",\"assume\":[{\"register\":\"a0\",\"equals\":\"1\",\"below\":\"2\"}]", "exactly one"),
      ("missing binary", "{\"format\":1,\"processor\":\"rv32i\",\"left\":\"missing.bin\",\"right\":[]}", "missing.bin") ] do
        results := (← errorCheck label text expected) :: results
    IO.FS.writeBinFile binary (ByteArray.mk #[])
    results := (← errorCheck "empty binary" "{\"format\":1,\"processor\":\"rv32i\",\"left\":\"claim-file-test.bin\",\"right\":[]}" "empty") :: results
    IO.FS.writeBinFile binary (ByteArray.mk #[1,2,3])
    results := (← errorCheck "short binary" "{\"format\":1,\"processor\":\"rv32i\",\"left\":\"claim-file-test.bin\",\"right\":[]}" "multiple of four") :: results
    for n in List.range 400 do
      let c := randomClaim n
      let result ← readText (ClaimFile.render c)
      results := check s!"round trip {n}" (match result with | .ok c' => decide (c' = c) | .error _ => false) :: results
    results := check "display claim" (Show.claim {left := [0x00b57533], right := [0x00008067], assume := [], mayDiffer := []} ==
      "Left:\n  1. 00b57533  and a0, a0, a1\nRight:\n  1. 00008067  ret\nEvery input counts.\nAll final registers and the return address are compared.\n") :: results
    for (w, expected) in [(0x00b50533#32, "add a0, a0, a1"), (0x00155513, "srli a0, a0, 1"),
      (0xfff50513, "addi a0, a0, -1"), (0x12345537, "lui a0, 0x12345"),
      (0x00008067, "ret"), (0, "not covered by the model")] do
      results := check s!"display {w.toHex}" (Show.word w == expected) :: results
    let registerOps : List (Nat × Nat × String) := [
      (0,0,"add"), (0,32,"sub"), (1,0,"sll"), (2,0,"slt"), (3,0,"sltu"),
      (4,0,"xor"), (5,0,"srl"), (5,32,"sra"), (6,0,"or"), (7,0,"and")]
    for (f3, f7, name) in registerOps do
      let w : Word := BitVec.ofNat 32 (f7 * 2^25 + 11 * 2^20 + 10 * 2^15 + f3 * 2^12 + 10 * 2^7 + 0x33)
      results := check s!"register {name}" (Show.word w == s!"{name} a0, a0, a1") :: results
    let immediateOps : List (Nat × Nat × String) := [
      (0,1,"addi"), (1,1,"slli"), (2,1,"slti"), (3,1,"sltiu"),
      (4,1,"xori"), (5,1,"srli"), (5,1025,"srai"), (6,1,"ori"), (7,1,"andi")]
    for (f3, imm, name) in immediateOps do
      let w : Word := BitVec.ofNat 32 (imm * 2^20 + 10 * 2^15 + f3 * 2^12 + 10 * 2^7 + 0x13)
      results := check s!"immediate {name}" (Show.word w == s!"{name} a0, a0, 1") :: results
    results := check "display ranges" (((Show.claim sample).splitOn "a1-a7, t0-t6").length == 2) :: results
    return .all results
end Tests.ClaimFile
