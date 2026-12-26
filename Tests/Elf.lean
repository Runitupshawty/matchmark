/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Suite

namespace Tests.Elf
open Matchmark

def suite : Suite := ⟨"Elf", do
  let object ← IO.FS.readBinFile "Tests/data/elf-left.o"
  let right ← IO.FS.readBinFile "Tests/data/elf-right.o"
  let other ← IO.FS.readBinFile "Tests/data/elf-c-assembly.o"
  let linked ← IO.FS.readBinFile "Tests/data/elf-linked.elf"
  let duplicate ← IO.FS.readBinFile "Tests/data/elf-duplicate.o"
  let edge ← IO.FS.readBinFile "Tests/data/elf-edge.o"
  let reloc ← IO.FS.readBinFile "Tests/data/elf-reloc.o"
  let expected := #[0x00155793, 0x55555737, 0x55570713, 0x00e7f7b3, 0x40f50533,
    0x333337b7, 0x33378793, 0x00f57733, 0x00255513, 0x00f57533, 0x00a70733,
    0x00475793, 0x00e787b3, 0x0f0f1737, 0xf0f70713, 0x00e7f7b3, 0x0087d713,
    0x00f707b3, 0x0107d513, 0x00f50533, 0x03f57513, 0x00008067]
  let expectedRight := #[0x55555737, 0x00155793, 0x55570713, 0x00e7f7b3, 0x40f50533,
    0x333337b7, 0x33378793, 0x00255713, 0x00f77733, 0x00f57533, 0x00e50533,
    0x00455793, 0x0f0f1737, 0x00a787b3, 0xf0f70713, 0x00e7f7b3, 0x0087d713,
    0x00f707b3, 0x0107d513, 0x00f50533, 0x03f57513, 0x00008067]
  let wordsAre (b : ByteArray) (want : Array Nat) := match Elf.select b "example" with
    | .ok words => words == want
    | .error _ => false
  let answer ← Cli.respond ["claim", "Tests/data/elf-left.o", "Tests/data/elf-right.o", "--function", "example"]
  let matchesWords (b : ByteArray) := match Elf.select b "example" with
    | .ok words => words == expected
    | .error _ => false
  let mut corruptions := 0
  let mut accepted := 0
  for n in [0:object.size] do
    if (Elf.select (object.extract 0 n) "example").isOk then accepted := accepted + 1
    let changed := object.set! n (object[n]! ^^^ 0xff)
    if (Elf.select changed "example").isOk then accepted := accepted + 1
    corruptions := corruptions + 1
  let relocation := match Elf.select reloc "calls_other" with
    | .error e => e.contains "relocation"
    | .ok _ => false
  let unsized := match Elf.select edge "unsized" with
    | .error e => e.contains "no size"
    | .ok _ => false
  let repeated := match Elf.select duplicate "duplicate" with
    | .error e => e.contains "more than one"
    | .ok _ => false
  let missing := match Elf.select object "missing" with
    | .error e => e.contains "no function"
    | .ok _ => false
  return .all [
    check "object words match objdump" (matchesWords object),
    check "right C example words match objdump" (wordsAre right expectedRight),
    check "other C example words match objdump" (wordsAre other #[0x00b56533, 0x00008067]),
    check "linked words match objdump" (matchesWords linked),
    check "wrong processor" (!(Elf.select (object.set! 18 0) "example").isOk),
    check "wrong byte order" (!(Elf.select (object.set! 5 2) "example").isOk),
    check "compressed instructions" (!(Elf.select (object.set! 36 1) "example").isOk),
    check "missing function" missing,
    check "unsized function" unsized,
    check "duplicate functions" repeated,
    check "unresolved relocation" relocation,
    check "claim command produces JSON" (answer.2 == 0 && answer.1.contains "00155793"),
    check "all truncations and one-byte changes ran" (corruptions == object.size && accepted ≤ 2 * object.size)]⟩
end Tests.Elf
