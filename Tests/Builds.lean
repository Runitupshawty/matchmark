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
  let tableBytes ← IO.FS.readBinFile "Tests/data/elf-table.elf"
  let dataReloc ← IO.FS.readBinFile "Tests/data/elf-data-reloc.o"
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
  let tableFile ← IO.ofExcept (Elf.File.read tableBytes |>.mapError IO.userError)
  let some rodata := tableFile.sections.find? (fun sec => (tableFile.sectionName sec).toOption == some ".rodata")
    | throw <| IO.userError "missing rodata"
  let some bss := tableFile.sections.find? (fun sec => (tableFile.sectionName sec).toOption == some ".bss")
    | throw <| IO.userError "missing bss"
  let some symtab := tableFile.sections.find? (·.kind == 2) | throw <| IO.userError "missing symbols"
  let some strings := tableFile.sections[symtab.link]? | throw <| IO.userError "missing strings"
  let mut valuePos := 0
  let mut valueNamePos := 0
  for i in [0:symtab.size / symtab.entry] do
    let p := symtab.offset + i * symtab.entry
    if let .ok offset := Elf.number tableBytes p 4 then
      if (Elf.stringAt tableBytes strings offset).toOption == some "value" then
        valuePos := p
        valueNamePos := strings.offset + offset
  if valuePos == 0 then throw <| IO.userError "missing value"
  let shStart ← IO.ofExcept (Elf.number tableBytes 32 4 |>.mapError IO.userError)
  let shStride ← IO.ofExcept (Elf.number tableBytes 46 2 |>.mapError IO.userError)
  let bssIdx := tableFile.sections.toList.zipIdx.find? (fun (sec, _) => sec.addr == bss.addr && sec.kind == 8)
  let some (_, bssIndex) := bssIdx | throw <| IO.userError "missing bss index"
  let changedTable := tableBytes.set! rodata.offset 3
  let changedSize := tableBytes.set! (valuePos + 8) 5
  let changedName := tableBytes.set! valueNamePos 119
  let changedBss := tableBytes.set! (shStart + shStride * bssIndex + 12) 0xb8
  let changedAs expected bytes := match Builds.compare tableBytes bytes with
    | .ok c => c.code == 2 && c.functions.all (fun (_, state) => state == .same) &&
      c.text.endsWith ("data differs: " ++ expected ++ "\n")
    | .error _ => false
  let tableSame := match Builds.compare tableBytes tableBytes with
    | .ok c => c.code == 0 && c.text.endsWith "data is the same\n"
    | .error _ => false
  let relocatedData := match Builds.compare dataReloc dataReloc with
    | .ok c => c.text.endsWith "data not compared: the linker still changes .data\n" && c.code == 2
    | .error _ => false
  let fullText := "same words but not covered  address: the model does not cover instruction 1, 00000517\n" ++
    "same words but not covered  calls: the model does not cover instruction 1, fe5ff0ef\n" ++
    "changed                     changed\n" ++
    "same words but not covered  leaves: instruction 1, fddff06f, leads out of the function\n" ++
    "only in new                 only_new\nonly in old                 only_old\n" ++
    "same words but not covered  runs_on: the code runs on past its last instruction\n" ++
    "same code                   same\nduplicate                   twice\n" ++
    "unreadable                  unsized: old: function unsized has no size\n" ++
    "data differs: .rodata\n" ++
    "there is code outside the functions, and these sections differ: .text\n"
  -- the two bytes at 24 are the low half of the entry address
  let textOf (a b : ByteArray) := match Builds.compare a b with
    | .ok c => some (c.code, c.text)
    | .error _ => none
  let otherEntry := tableBytes.set! 24 ((tableBytes.get! 24) + 4)
  let some text := tableFile.sections.find? (fun sec => (tableFile.sectionName sec).toOption == some ".text")
    | throw <| IO.userError "missing text"
  let mut functionPos := 0
  for i in [0:symtab.size / symtab.entry] do
    let p := symtab.offset + i * symtab.entry
    if (Elf.number tableBytes (p + 12) 1).toOption.map (· % 16) == some 2 then functionPos := p
  -- the function now ends before its last instruction, which then differs
  let shortSymbol := tableBytes.set! (functionPos + 8) 16
  let changedTail := shortSymbol.set! (text.offset + 18) 1
  let writableData := tableBytes.set! (shStart + shStride * bssIndex + 8) 2
  let some functionName := (List.range (tableBytes.size - 9)).find? (fun i =>
      tableBytes.extract i (i + 9) == "add_table".toUTF8)
    | throw <| IO.userError "missing function name"
  let forgedName := tableBytes.set! (functionName + 3) 10
  -- every function symbol of this object gets the size 0, so the linker changes code outside them
  let unsizedReloc := Id.run do
    let number pos len := (Elf.number reloc pos len).toOption.getD 0
    let mut bytes := reloc
    for i in [0:number 48 2] do
      let header := number 32 4 + number 46 2 * i
      if number (header + 4) 4 == 2 then
        for j in [0:number (header + 20) 4 / 16] do
          let symbol := number (header + 16) 4 + 16 * j
          if number (symbol + 12) 1 % 16 == 2 then bytes := bytes.set! (symbol + 8) 0
    return bytes
  let clean : Builds.Comparison := ⟨[("a", .same), ("b", .changed)], .ok [], []⟩
  let nasty := ["", ".", "..", "A", "a", "a-2", "A", "CON", "con.txt", "prn", "aux", "nul",
    "com1", "com9.x", "lpt1", "LPT9.foo", "com0", "lpt10", "x/y", "x\\y", "x:y", "x*y",
    "x?y", "x\"y", "x<y", "x>y", "x|y", "é", "_", "-", ".hidden", "a b", "a\nb"]
  let filenames := Builds.fileNames nasty
  let code := Builds.exitCode clean
  return .all [
    check "portable filenames" (Builds.fileNames ["abc-Z_09.txt", ".hidden", "", "a/b", "é"] ==
      ["abc-Z_09.txt.json", "_hidden.json", "_.json", "a_b.json", "_-2.json"]),
    check "filename collisions include generated names" (Builds.fileNames ["a", "A", "a-2", "a"] ==
      ["a.json", "A-2.json", "a-2-2.json", "a-3.json"]),
    check "windows device names" (Builds.fileNames ["CON", "prn.txt", "Aux", "nul", "com1", "COM9.x",
      "lpt1", "LPT9.foo", "com0", "lpt10"] ==
      ["_CON.json", "_prn.txt.json", "_Aux.json", "_nul.json", "_com1.json", "_COM9.x.json",
       "_lpt1.json", "_LPT9.foo.json", "com0.json", "lpt10.json"]),
    check "filename length" (Builds.fileNames [String.ofList (List.replicate 101 'a')] ==
      [String.ofList (List.replicate 100 'a') ++ ".json"]),
    check "nasty filenames are unique ignoring case" (filenames.length == nasty.length &&
      (filenames.map String.toLower).eraseDups.length == nasty.length),
    check "equivalent changed function" (code [("b", .equivalent)] == 0),
    check "missing answer" (code [] == 2),
    check "unknown and no claim" (code [("b", .unknown)] == 2 && code [("b", .noClaim)] == 2),
    check "error and difference precedence" (code [("b", .error)] == 3 &&
      code [("b", .error), ("c", .different)] == 1),
    check "other function states" ([Builds.State.onlyOld, .onlyNew, .duplicate, .uncovered "x",
      .unreadable "x"].all fun state => Builds.exitCode ⟨[("a", state)], .ok [], []⟩ [] == 2),
    check "data and outside affect exit" (Builds.exitCode ⟨[], .ok ["x"], []⟩ [] == 2 &&
      Builds.exitCode ⟨[], .error "x", []⟩ [] == 2 && Builds.exitCode ⟨[], .ok [], ["x"]⟩ [] == 2),
    check "entry address changed" (textOf tableBytes otherEntry ==
      some (2, "same code                   add_table\ndata is the same\nentry address differs\n")),
    check "code past a symbol changed" ((textOf shortSymbol changedTail).any fun (code, out) =>
      code == 2 && out.endsWith
        "data is the same\nthere is code outside the functions, and these sections differ: .text\n"),
    check "a change inside a function is not other code" (textOf tableBytes (tableBytes.set! (text.offset + 18) 1) ==
      some (2, "changed                     add_table\ndata is the same\n")),
    check "code past a symbol only in the new file" ((textOf tableBytes changedTail).any fun (_, out) =>
      out.endsWith "there is code outside the functions, and these sections differ: .text\n"),
    check "linker changes code outside the functions" ((textOf unsizedReloc unsizedReloc).any fun (code, out) =>
      code == 2 && out.endsWith "code outside the functions not compared: the linker still changes .text\n"),
    check "section permissions changed" ((textOf tableBytes writableData).any fun (code, out) =>
      code == 2 && out.endsWith "data differs: .bss\n"),
    check "a name cannot start a line" ((textOf forgedName forgedName).any fun (_, out) =>
      out == "same code                   add?table\ndata is the same\n"),
    check "table against itself" tableSame,
    check "table number changed" (changedAs ".rodata" changedTable),
    check "variable size changed" (changedAs "variables" changedSize),
    check "variable name changed" (changedAs "variables" changedName),
    check "bss address changed" (changedAs ".bss" changedBss),
    check "data relocation" relocatedData,
    check "full comparison text" (match Builds.compare oldBytes newBytes with
      | .ok c => c.text == fullText
      | .error _ => false),
    check "function comparison" ((compare oldBytes newBytes).toOption == some expected),
    check "identical files have no changed or missing functions" identical,
    check "stripped program is rejected" (match compare stripped stripped with
      | .error e => e == "no function symbols; the program may be stripped"
      | .ok _ => false),
    check "compressed and uncompressed code differs"
      ((compare object compressed).toOption == some [("example", .changed)]),
    check "unresolved relocation is unreadable" relocation]⟩
end Tests.Builds
