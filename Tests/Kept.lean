/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Cli
import Tests.Different
import Tests.Judge
import Tests.Samples

/-!
Checks that kept proofs save a search and never give a wrong verdict. Everything is kept in throwaway
folders, not in the user's cache folder.
-/

namespace Tests.Kept

open Matchmark Matchmark.Prove Samples
open System (FilePath)
open Tests.Cli (expect tamper swap)

/-- `compare` with the folder `answers`, and how often it searched. The search comes up with `proposal`. -/
def compare (answers claim : FilePath) (proposal : Proposal) (options : List String := []) :
    IO ((String × UInt32) × Nat) := do
  let searches ← IO.mkRef 0
  let answer ← Matchmark.Cli.respond (["compare", claim.toString] ++ options)
    (fun _ _ _ => do searches.modify (· + 1); return proposal) (some answers)
  return (answer, ← searches.get)

/-- The certificates in a folder. -/
def entries (answers : FilePath) : IO (List String) := do
  unless ← answers.pathExists do return []
  return (← answers.readDir).toList.map (·.fileName) |>.filter (· ≠ "lock")

def note : String := "Used a kept proof"

/-- What is kept, what is used again, and what `--fresh` does. -/
def reuse (dir : FilePath) (name word : String) (code : UInt32) (proposal : Proposal) (mentions : String) :
    IO Result := do
  let answers := dir / s!"reuse-{name}"
  let claim := dir / name
  let (_, _) ← compare answers claim (.none "no proof")
  let afterUnknown ← entries answers
  let _ ← compare answers claim proposal ["--fresh"]
  let afterFresh ← entries answers
  let (first, firstSearches) ← compare answers claim proposal
  let (second, secondSearches) ← compare answers claim (.none "it searched")
    ["--certificate", (dir / s!"certificate-{name}").toString]
  let rechecked ← Matchmark.Cli.respond ["recheck", (dir / s!"certificate-{name}").toString, "--claim", claim.toString]
  let (json, _) ← compare answers claim (.none "it searched") ["--json"]
  let (markdown, _) ← compare answers claim (.none "it searched") ["--markdown"]
  let (fresh, freshSearches) ← compare answers claim (.none "it searched") ["--fresh"]
  return .all [
    check s!"{name}: unknown is not kept: {afterUnknown}" afterUnknown.isEmpty,
    check s!"{name}: --fresh keeps nothing: {afterFresh}" afterFresh.isEmpty,
    expect s!"{name}: first run" first word code mentions,
    check s!"{name}: the first run searches" (firstSearches == 1 && !first.1.contains note),
    expect s!"{name}: second run" second word code mentions,
    check s!"{name}: the second run does not search and says so: {second.1}" <|
      secondSearches == 0 && second.1.contains note,
    expect s!"{name}: a certificate from a kept proof" rechecked word code,
    check s!"{name}: JSON for a kept proof: {json.1}" <| json.1.contains "\"keptProof\":true",
    check s!"{name}: Markdown for a kept proof: {markdown.1}" <|
      markdown.1.startsWith s!"## Matchmark: {word}\n" && markdown.1.contains note &&
        markdown.1.contains "`--fresh` searches anew",
    expect s!"{name}: --fresh" fresh "unknown" 2 "it searched",
    check s!"{name}: --fresh searches" (freshSearches == 1)]

/--
Puts other files in the place of a kept certificate. No verdict may come from them: the search starts,
and here it finds nothing.
-/
def replaced (dir : FilePath) (label name : String) (claim : Claim) (replace : FilePath → IO Unit) :
    IO Result := do
  let answers := dir / s!"replaced-{label}"
  let entry := answers / Prove.Kept.name (.rv32 claim)
  IO.FS.createDirAll answers
  replace entry
  let (answer, searches) ← compare answers (dir / name) (.none "nothing found")
  let stillThere ← entry.pathExists
  return .all [
    expect s!"{label}: no verdict from it" answer "unknown" 2 "nothing found",
    check s!"{label}: it searched" (searches == 1),
    check s!"{label}: refused entry is discarded even when search finds nothing" (!stillThere)]

/-- After a kept certificate was refused, what the search finds takes its place. -/
def repaired (dir same differs : FilePath) : IO Result := do
  let answers := dir / "repaired"
  let claim := dir / "orAdd.json"
  Certificate.write (answers / Prove.Kept.name (.rv32 orAdd))
    ⟨.rv32 orAdd, .equivalent, none, none, Certificate.thisProgram⟩ [] same
  let (found, searches) ← compare answers claim (.different orAddInput differs)
  let (again, noSearches) ← compare answers claim (.none "nothing found")
  return .all [
    expect "a wrong kept proof, and a search that finds one" found "different" 1,
    check s!"it searched and says nothing of a kept proof: {found.1}" (searches == 1 && !found.1.contains note),
    expect "the kept proof after that" again "different" 1 note,
    check "no more search" (noSearches == 0)]

/-- Attempts to get a wrong verdict from the folder. -/
def attacks (dir same differs : FilePath) : IO Result := do
  let equal : Certificate := ⟨.rv32 swapped, .equivalent, none, none, Certificate.thisProgram⟩
  let unequal : Certificate := ⟨.rv32 orAdd, .different, some orAddInput, none, Certificate.thisProgram⟩
  let good (entry : FilePath) := Certificate.write entry equal [] same
  -- for two pieces of code that differ
  let onDifferent (label : String) := replaced dir label "orAdd.json" orAdd
  -- for two that do the same
  let onSame (label : String) := replaced dir label "swapped.json" swapped
  let nonsense (label file : String) (content : ByteArray) := onSame label fun entry => do
    good entry
    IO.FS.writeBinFile (entry / file) content
  let binary : ByteArray := ⟨(Array.range 5000).map fun n => (255 - n % 256).toUInt8⟩
  sideBySide [
    onDifferent "a certificate for another claim" good,
    onDifferent "a proof for another claim under this claim" fun entry =>
      Certificate.write entry { equal with claim := .rv32 orAdd } [] same,
    onDifferent "a proof of different as equivalent" fun entry =>
      Certificate.write entry { unequal with verdict := .equivalent, input := none } [] differs,
    onDifferent "an input that shows nothing" fun entry =>
      Certificate.write entry { unequal with input := some {} } [] differs,
    onDifferent "no input" fun entry => Certificate.write entry { unequal with input := none } [] differs,
    onDifferent "an Arm input" fun entry => Certificate.write entry
      { unequal with claim := .armv6m Tests.Judge.armDifference, input := none,
                     armInput := some ([(14, 1#32)], ⟨false, false, false, false⟩) } [] differs,
    onSame "a certificate for different" fun entry => Certificate.write entry unequal [] differs,
    onSame "a proof of different under this claim" fun entry =>
      Certificate.write entry { unequal with claim := .rv32 swapped } [] differs,
    onSame "half a proof" fun entry => do
      good (dir / "whole")
      tamper (dir / "whole") entry "proof.export" fun text => some (text.take (text.length / 2)).toString,
    nonsense "words as proof" "proof.export" "equivalent\n".toUTF8,
    nonsense "bytes as proof" "proof.export" binary,
    nonsense "nothing as proof" "proof.export" .empty,
    nonsense "words as certificate" "certificate.json" "equivalent\n".toUTF8,
    nonsense "bytes as certificate" "certificate.json" binary,
    nonsense "bytes as claim" "claim.json" binary,
    onSame "a folder as proof" fun entry => do
      good entry
      IO.FS.removeFile (Certificate.proof entry)
      IO.FS.createDir (Certificate.proof entry),
    onSame "an empty folder" fun entry => IO.FS.createDir entry,
    onSame "a file" fun entry => IO.FS.writeFile entry "equivalent\n"]

/-- Small claims, no two alike, for certificates that are never judged. -/
def small (n : Nat) : Certificate :=
  ⟨.rv32 (claim [0x00000513#32 ||| BitVec.ofNat 32 n <<< 20] []), .equivalent, none, none, Certificate.thisProgram⟩

/-- The proof that is kept for a claim. -/
def found (answers : FilePath) (c : Certificate) : IO (Option String) :=
  IO.FS.withTempDir fun dir => do
    match ← Prove.Kept.find answers c.claim dir with
    | .equivalent proof => return some (← IO.FS.readFile proof)
    | _ => return none

/-- The folder stays within its limit, and what was used last stays. -/
def limited (dir : FilePath) : IO Result := do
  let answers := dir / "limited"
  let proof := dir / "limited.export"
  IO.FS.writeFile proof ("".pushn 'x' 100000)
  let keep (n : Nat) := do
    Prove.Kept.keep answers (small n) [] proof (limit := 250000)
    -- some file systems count time in steps of a few milliseconds
    IO.sleep 50
  keep 1
  keep 2
  let _ ← found answers (small 1)
  IO.sleep 50
  -- what a stopped run and somebody else left there
  IO.FS.createDir (answers / "new")
  IO.FS.writeFile (answers / "new" / "proof.export") "half"
  IO.FS.writeFile (answers / "stray") "stray"
  keep 3
  let there ← [1, 2, 3].mapM fun n => return (← found answers (small n)).isSome
  let count := (← entries answers).length
  IO.FS.writeFile proof ("".pushn 'x' 300000)
  keep 4
  let large := (← found answers (small 4)).isSome
  let after := (← entries answers).length
  return .all [
    check s!"the one not used for the longest time is deleted: {there}" (there == [true, false, true]),
    check s!"nothing else is in the folder: {count}" (count == 2),
    check s!"a proof above the limit is not kept, and the others stay: {large}, {after}" <|
      !large && after == 2]

/-- Many runs at the same time: each gets a whole proof for its own claim, or finds nothing. -/
def together (dir same : FilePath) : IO Result := do
  let answers := dir / "together"
  let runs ← (List.range 8).mapM fun run => IO.asTask (prio := .dedicated) do
    let proof := dir / s!"together-{run}.export"
    let mut bad := 0
    for round in List.range 25 do
      let n := (run + round) % 3
      -- a proof tells for which claim it is, and its length depends on the run
      IO.FS.writeFile proof ("".pushn (Char.ofNat (97 + n)) (100000 + run))
      Prove.Kept.keep answers (small n) [] proof (limit := if round % 5 == 0 then 250000 else 1000000)
      for n in List.range 3 do
        if let some text ← found answers (small n) then
          unless text.length ≥ 100000 && text.length < 100008 && text.all (· == Char.ofNat (97 + n)) do
            bad := bad + 1
    return bad
  let bad ← runs.mapM fun task => IO.ofExcept task.get
  let left ← entries answers
  -- and the same with the whole command
  let answers := dir / "together-compare"
  let answered ← (List.range 3).mapM fun _ => IO.asTask (prio := .dedicated) <|
    compare answers (dir / "swapped.json") (.equivalent same)
  let answered ← answered.mapM fun task => IO.ofExcept task.get
  let kept ← entries answers
  return .all <| [
    check s!"runs at the same time get whole proofs: {bad}" (bad.all (· == 0)),
    check s!"they leave only whole certificates: {left}" (!left.isEmpty && !left.contains "new"),
    check s!"the same claim at the same time is kept once: {kept}" (kept.length == 1)] ++
    answered.map fun (answer, _) => expect "the same claim at the same time" answer "equivalent" 0

/-- A link in the cache must not let a run overwrite a file outside it. -/
def links (dir : FilePath) : IO Result := do
  let outside := dir / "outside"
  let target := dir / "link-test"
  let proof := dir / "link-proof"
  IO.FS.writeFile outside "keep me"
  IO.FS.writeFile proof "proof"
  IO.FS.createDirAll target
  let link (source destination : FilePath) := IO.Process.output {
    cmd := "python3", args := #["-c", "import os,sys; os.symlink(sys.argv[1],sys.argv[2])",
      source.toString, destination.toString] }
  let created ← link outside (target / "lock")
  if created.exitCode != 0 then
    -- Some Windows installations do not permit creating symbolic links.
    return check "symbolic links unavailable" true
  Prove.Kept.keep target (small 1) [] proof
  let lockSafe := (← IO.FS.readFile outside) == "keep me"
  IO.FS.removeFile (target / "lock")
  Prove.Kept.keep target (small 1) [] proof
  let entry := target / Prove.Kept.name (small 1).claim
  IO.FS.removeFile (entry / "used")
  let _ ← link outside (entry / "used")
  let _ ← found target (small 1)
  let markerSafe := (← IO.FS.readFile outside) == "keep me"
  let outsideDir := dir / "outside-directory"
  IO.FS.createDir outsideDir
  IO.FS.writeFile (outsideDir / "sentinel") "keep me"
  let other := dir / "linked-entries"
  IO.FS.createDir other
  let _ ← link outsideDir (other / Prove.Kept.name (small 1).claim)
  let _ ← found other (small 1)
  Prove.Kept.forget other (small 1).claim
  let _ ← link outsideDir (other / "new")
  Prove.Kept.keep other (small 1) [] proof
  let outsideSafe := (← IO.FS.readFile (outsideDir / "sentinel")) == "keep me"
  let nested := other / Prove.Kept.name (small 1).claim / "nested-link"
  let nestedLink ← link outsideDir nested
  Prove.Kept.forget other (small 1).claim
  let nestedSafe := nestedLink.exitCode == 0 && (← (outsideDir / "sentinel").pathExists)
  let linkedFolder := dir / "linked-folder"
  let _ ← link outsideDir linkedFolder
  Prove.Kept.keep linkedFolder (small 1) [] proof
  let folderSafe := !(← (outsideDir / "lock").pathExists)
  return .all [check "a lock link cannot truncate another file" lockSafe,
    check "a used-marker link cannot overwrite another file" markerSafe,
    check "entry and temporary links cannot delete outside files" outsideSafe,
    check "a nested directory link cannot delete outside files" nestedSafe,
    check "a linked answers folder is refused" folderSafe]

/-- Oversized proofs are not read into memory or kept. -/
def oversized (dir : FilePath) : IO Result := do
  let answers := dir / "oversized"
  let proof := dir / "oversized-proof"
  let made ← IO.Process.output { cmd := "python3", args := #["-c",
    "import sys; f=open(sys.argv[1], 'wb'); f.truncate(64000001); f.close()", proof.toString] }
  unless made.exitCode == 0 do throw <| IO.userError "could not create the oversized test file"
  Prove.Kept.keep answers (small 1) [] proof
  let noEntry := (← entries answers).isEmpty
  let entry := answers / Prove.Kept.name (small 1).claim
  IO.FS.createDirAll entry
  IO.FS.writeFile (entry / "claim.json") "{}"
  IO.FS.writeFile (entry / "certificate.json") "{}"
  IO.FS.rename proof (entry / "proof.export")
  let proposal ← found answers (small 1)
  return .all [check "an oversized proof is not kept" noEntry,
    check "an oversized kept proof is refused" proposal.isNone]

/-- The key includes the whole claim and distinguishes processor models. -/
def names : Result :=
  let original := Prove.Kept.name (.rv32 swapped)
  .all [
    check "conditions are part of the key"
      (original != Prove.Kept.name (.rv32 { swapped with assume := [.eq 10#5 1#32] })),
    check "excluded registers are part of the key"
      (original != Prove.Kept.name (.rv32 { swapped with mayDiffer := [10#5] })),
    check "the processor is part of the key"
      (original != Prove.Kept.name (.armv6m Tests.Judge.armDifference))]

/-- Object-key order does not change the claim; an old version label does not bypass the judge. -/
def orderAndVersion (dir same : FilePath) : IO Result := do
  let answers := dir / "order-and-version"
  let reordered := dir / "reordered.json"
  IO.FS.writeFile reordered
    "{\"right\":[\"00a58533\",\"00008067\"],\"left\":[\"00b50533\",\"00008067\"],\"processor\":\"rv32i\",\"format\":1}"
  let _ ← compare answers (dir / "swapped.json") (.equivalent same)
  let file := answers / Prove.Kept.name (.rv32 swapped) / "certificate.json"
  let text ← IO.FS.readFile file
  IO.FS.writeFile file (text.replace Certificate.thisProgram "an earlier version")
  let (answer, searches) ← compare answers reordered (.none "searched")
  return .all [expect "reordered keys and an old version label" answer "equivalent" 0 note,
    check "reordered keys share the entry and the proof is judged" (searches == 0)]

/-- A folder that cannot be used costs a search and nothing else. -/
def unusable (dir same : FilePath) : IO Result := do
  let file := dir / "not-a-folder"
  IO.FS.writeFile file ""
  let (answer, searches) ← compare (file / "answers") (dir / "swapped.json") (.equivalent same)
  return .all [expect "a cache folder that cannot be used" answer "equivalent" 0,
    check "it searches then" (searches == 1)]

/-- The built command uses the user's cache folder. It has no compiled lemmas there, so it did not search. -/
def program (dir same : FilePath) : IO Result := do
  let cache := dir / "user-cache"
  let equal : Certificate := ⟨.rv32 swapped, .equivalent, none, none, Certificate.thisProgram⟩
  Prove.Kept.keep (cache / "matchmark" / "answers") equal [] same
  let done ← IO.Process.output {
    cmd := ".lake/build/bin/matchmark", args := #["compare", (dir / "swapped.json").toString]
    env := #[("XDG_CACHE_HOME", some cache.toString)] }
  let there := (← (cache / "matchmark").readDir).toList.map (·.fileName)
  return .all [expect "the built command" (done.stdout, done.exitCode) "equivalent" 0 note,
    check s!"the built command did not search: {there}" (there == ["answers"])]

def suite : Suite where
  name := "kept proofs"
  run _ := IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "swapped.json") (ClaimFile.render swapped)
    IO.FS.writeFile (dir / "orAdd.json") (ClaimFile.render orAdd)
    let same ← proofOf do (← Workshop.setUp (dir / "same") swapped).try swappedProof 120
    let differs ← proofOf do
      Different.prove (← Workshop.setUp (dir / "differs") orAdd) orAddInput 120
    sideBySide [
      reuse dir "swapped.json" "equivalent" 0 (.equivalent same) "",
      reuse dir "orAdd.json" "different" 1 (.different orAddInput differs)
        "a0 is 0x00000003 after the left code and 0x00000004 after the right code",
      attacks dir same differs, repaired dir same differs,
      limited dir, together dir same, links dir, oversized dir, pure names,
      orderAndVersion dir same, unusable dir same, program dir same]

end Tests.Kept
