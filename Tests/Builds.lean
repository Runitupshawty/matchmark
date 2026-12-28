/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Builds
import Tests.Suite

namespace Tests.Builds
open Matchmark

def suite : Suite := ⟨"builds", do
  let oldBytes ← IO.FS.readBinFile "Tests/data/elf-builds-old.elf"
  let newBytes ← IO.FS.readBinFile "Tests/data/elf-builds-new.elf"
  let object ← IO.FS.readBinFile "Tests/data/elf-left.o"
  let compressed ← IO.FS.readBinFile "Tests/data/elf-compressed.o"
  let reloc ← IO.FS.readBinFile "Tests/data/elf-reloc.o"
  let compare (a b : ByteArray) := do
    let a ← Elf.File.read a
    let b ← Elf.File.read b
    Builds.functions a b
  let expected : List (String × Builds.State) := [
    ("address", .uncovered "the model does not cover instruction 1, 00000517"),
    ("calls", .uncovered "the model does not cover instruction 1, fe5ff0ef"),
    ("changed", .changed),
    ("leaves", .uncovered "instruction 1, fddff06f, leads out of the function"),
    ("only_new", .onlyNew), ("only_old", .onlyOld),
    ("runs_on", .uncovered "the code runs on past its last instruction"),
    ("same", .same), ("twice", .duplicate),
    ("unsized", .unreadable "old: function unsized has no size")]
  let identical := match compare oldBytes oldBytes with
    | .ok xs => xs.all fun (_, state) => state != .changed && state != .onlyOld && state != .onlyNew
    | .error _ => false
  let stripped := Id.run do
    let mut bytes := oldBytes
    let start := (Elf.number bytes 32 4).toOption.getD 0
    let stride := (Elf.number bytes 46 2).toOption.getD 0
    let count := (Elf.number bytes 48 2).toOption.getD 0
    for i in [0:count] do
      let pos := start + stride * i + 4
      if (Elf.number bytes pos 4).toOption == some 2 then bytes := bytes.set! pos 0
    return bytes
  let relocation := match compare reloc reloc with
    | .ok xs => xs.any fun (name, state) => name == "calls_other" && match state with
      | .unreadable _ => true
      | _ => false
    | .error _ => false
  return .all [
    check "function comparison" ((compare oldBytes newBytes).toOption == some expected),
    check "identical files have no changed or missing functions" identical,
    check "stripped program is rejected" (match compare stripped stripped with
      | .error e => e == "no function symbols; the program may be stripped"
      | .ok _ => false),
    check "compressed and uncompressed code differs"
      ((compare object compressed).toOption == some [("example", .changed)]),
    check "unresolved relocation is unreadable" relocation]⟩
end Tests.Builds
