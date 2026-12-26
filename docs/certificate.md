# Certificates

`matchmark compare CLAIM --certificate FOLDER` keeps a verdict together with its proof. Whoever gets
the folder can check it without trusting you, your computer or the search that found the proof:

```sh
matchmark recheck FOLDER --claim CLAIM
```

Always give your own claim file with `--claim`. Without it you only learn that the proof is good for
the question in the folder, and you have to compare that question with yours by eye.

## What is in the folder

| File | What it is |
|---|---|
| `claim.json` | The [claim](claim-file.md), with all code written out |
| `certificate.json` | The verdict and what goes with it |
| `proof.export` | The proof, in the format that Lean's proof checkers read. Usually 4 to 8 MB |

`certificate.json` has these keys:

| Key | Meaning |
|---|---|
| `format` | Always `1` |
| `verdict` | `equivalent` or `different` |
| `input` | Only with `different`: register values that show a difference. All others are 0 |
| `madeBy` | The version of Matchmark, and the version of Lean it was built with |
| `proofCheckers` | The programs that accepted the proof back then |
| `axioms` | What the proof may take for granted in mathematics: Lean's three standard axioms |
| `takesForGranted` | What has to be true about the real world for the verdict to hold there |
| `doesNotSay` | What the verdict leaves open |

`recheck` believes none of this. It reads the claim, the verdict and the proof, writes the exact
statement down itself and has the proof judged again.

## What makes a certificate worthless

`recheck` answers `rejected` if the proof does not prove this verdict for this claim, if it uses any
other axiom, if a proof checker refuses it, or if a file is missing or not as Matchmark writes it. It
never builds or runs anything from the folder.

A certificate belongs to one version of Matchmark, because the proof is about that version's
processor model. After a change to the model the proof has to be made again. `recheck` then rejects
the old one and names both versions.
