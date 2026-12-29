/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Certificate
import Matchmark.Prove

/-!
# Proofs that were found before

The certificate of each verdict is kept in the user's cache folder, so that the same claim needs no
second search.

Nothing here is trusted, and neither is what lies in the folder. A kept proof is only a `Proposal`, like
one that the search has just made: the judge gets it together with the claim that is asked about now.
If somebody changed or mixed up the files, it refuses them, and the search starts.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Kept

open System (FilePath)

/-- How many bytes the kept certificates may take together. Most have 8 to 26 MB. -/
def limit : Nat := 1000000000

/-- The folder for them, if the user has a cache folder. -/
def folder : IO (Option FilePath) :=
  return (← Library.cache).map (· / "matchmark" / "answers")

/--
The name for a claim's certificate. It also depends on the version and on the files that give a verdict
its meaning. If two claims ever get the same name, the judge refuses the proof of the other one.
-/
def name (claim : Challenge.AnyClaim) : String :=
  toString <| hash (Certificate.thisProgram, Project.files, ClaimFile.renderAny claim)

/-- A directory whose last component is not a symbolic link. -/
private def plainDirectory (path : FilePath) : IO Bool := do
  let some parent := path.parent | return false
  let some name := path.fileName | return false
  return (← path.symlinkMetadata).type == .dir &&
    (← IO.FS.realPath path) == (← IO.FS.realPath parent) / name

/--
Does something with the folder while no other run does. If it fails, there is no result: a cache that
does not work must not stop anybody.
-/
private def locked {α : Type} (folder : FilePath) (act : IO α) : IO (Option α) := do
  try
    -- Do not follow an answers folder replaced by a symbolic link.
    if (← folder.symlinkMetadata.toBaseIO).isOk then
      unless ← plainDirectory folder do throw <| IO.userError "cache is not a folder"
    IO.FS.createDirAll folder
    unless ← plainDirectory folder do
      throw <| IO.userError "cache is not a folder"
    let lockPath := folder / "lock"
    -- Exclusive creation never follows an existing link. Opening an existing lock for
    -- reading avoids truncating it, even if somebody replaced it with a link.
    let lock ← try IO.FS.Handle.mk lockPath .writeNew catch _ => do
      unless (← lockPath.symlinkMetadata).type == .file do
        throw <| IO.userError "cache lock is not a file"
      IO.FS.Handle.mk lockPath .read
    unless (← lockPath.symlinkMetadata).type == .file do
      throw <| IO.userError "cache lock is not a file"
    lock.lock
    try some <$> act finally lock.unlock
  catch _ => return none

/-- Deletes whatever is there, but nothing that a link leads to. -/
private partial def remove (path : FilePath) : IO Unit := do
  -- Windows treats a directory link as a directory; remove the link before reading it.
  if let .ok _ ← (IO.FS.removeDir path).toBaseIO then return
  let .ok data ← path.symlinkMetadata.toBaseIO | return
  if data.type == .dir then
    for entry in ← path.readDir do remove entry.path
    IO.FS.removeDir path
  else IO.FS.removeFile path

/-- The file whose time says when a certificate was last of use. -/
private def used (entry : FilePath) : FilePath := entry / "used"

/-- Deletes the certificates that were not used for the longest time, until the rest is within the limit. -/
private def trim (folder : FilePath) (limit : Nat) : IO Unit := do
  let mut entries := #[]
  for entry in ← folder.readDir do
    if entry.fileName == "lock" then continue
    let measured ← (do
      let files ← (← entry.path.readDir).mapM (·.path.metadata)
      return ((← (used entry.path).metadata).modified, (files.map (·.byteSize.toNat)).sum) : IO _).toBaseIO
    match measured with
    | .ok (time, size) => entries := entries.push (time, size, entry.path)
    | .error _ => remove entry.path
  let mut total := 0
  for (_, size, path) in entries.qsort fun a b => b.1 < a.1 do
    if total + size ≤ limit then total := total + size else remove path

/--
What was kept for a claim, as a proposal for the judge. The proof is copied into `dir`, so another run may
replace or delete the kept one meanwhile.
-/
def find (folder : FilePath) (claim : Challenge.AnyClaim) (dir : FilePath) : IO Proposal := do
  let proposal ← locked folder do
    let entry := folder / name claim
    unless ← plainDirectory entry do
      throw <| IO.userError "cache entry is not a folder"
    -- Refuse special files and unusually large input before reading any untrusted bytes.
    for (file, maximum) in [("claim.json", 4000000), ("certificate.json", 4000000),
        ("proof.export", 64000000)] do
      let data ← (entry / file).symlinkMetadata
      unless data.type == .file && data.byteSize.toNat ≤ maximum do
        throw <| IO.userError "cache file is not a regular file of a usable size"
    let c ← Certificate.read entry
    let copy := dir / "kept.export"
    IO.FS.writeBinFile copy (← IO.FS.readBinFile (Certificate.proof entry))
    remove (used entry)
    let marker ← IO.FS.Handle.mk (used entry) .writeNew
    marker.putStr "\n"
    return match c.verdict, c.input, c.armInput with
      | .equivalent, _, _ => .equivalent copy
      | .different, some input, _ => .different input copy
      | .different, none, some input => .armDifferent input copy
      | .different, none, none => .none "The kept certificate names no input."
  return proposal.getD (.none "No proof was kept.")

/-- Discard a refused entry so a failed search will not leave it to be retried forever. -/
def forget (folder : FilePath) (claim : Challenge.AnyClaim) : IO Unit :=
  discard <| locked folder do remove (folder / name claim)

/--
Keeps a certificate in place of an earlier one for the same claim. A certificate of `different` that names no
input, such as one about calls, is not kept: `find` could not use it.
-/
def keep (folder : FilePath) (c : Certificate) (checkers : List String) (exported : FilePath)
    (limit : Nat := limit) : IO Unit := do
  if c.verdict == .different && c.input.isNone && c.armInput.isNone then return
  let .ok metadata ← exported.metadata.toBaseIO | return
  unless metadata.type == .file && metadata.byteSize.toNat ≤ 64000000 do return
  discard <| locked folder do
    -- under another name until it is complete, in case this run is stopped
    let new := folder / "new"
    remove new
    try
      Certificate.write new c checkers exported
      IO.FS.writeFile (used new) "\n"
      let entry := folder / name c.claim
      remove entry
      IO.FS.rename new entry
    finally remove new
    trim folder limit

end Matchmark.Prove.Kept
