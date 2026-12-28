---
name: read-trusted-code
description: Use when you read someone else's change to trusted code, including ClaimFile, the model, the judge or verdict output.
---

# Read trusted code

Follow the rules in [Reading trusted code](../../../../AGENTS.md#reading-trusted-code).
A reading tries to expose a wrong verdict; it is more than looking at the diff.

## 1. Find the change

- Run `lake build` first; an old build can make the trials describe another version.

- Run `python3 tools/readings.py` on the branch to see which files lack a reading.
- Find the prior versions in [reading notes](../../../../docs/readings/README.md), then compare each file with its recorded version using `git diff <recorded-blob> HEAD:<file>`. The notes record a Git content name, not a commit.
- For a queue task, `python3 tools/tasks.py read <id>` takes the reading, creates `read/<id>` and records that claim in a commit. That commit is not the reading.
- Write down what could make a wrong `equivalent` or `different` before trying it.
- If a trusted function changes parameters or result type, use `git grep` to inspect every caller and what happens if it ignores the new part.

## 2. Try to break the claim

| File | Ask and try | Start with |
|---|---|---|
| `RV32.lean`, `Armv6M.lean` | From the manual, write the operation independently in Python before reading Lean. Compare many random runs and all pairs of corner values. Try all field combinations of new instructions and ensure uncovered words are refused. For 16-bit instructions compare all 65,536 halfwords with your own decoder. | `tools/model_check.py`, `tools/arm_model_check.py`, `tools/arm_decode_check.py` |
| `Claim.lean`, `ArmClaim.lean` | Try a real difference in an omitted register, a byte outside parts, overlapping parts and the return target. Try impossible conditions. | [Tests/Memory.lean](../../../../Tests/Memory.lean), [Tests/ArmClaim.lean](../../../../Tests/ArmClaim.lean) |
| `Challenge.lean` | Does the written statement mean the same claim for names, negative numbers and empty lists? | [Tests/Project.lean](../../../../Tests/Project.lean) |
| `ClaimFile.lean` | Try small errors, duplicate and extra keys, and numbers that do not fit. Render then read a claim back. | [Tests/ClaimFile.lean](../../../../Tests/ClaimFile.lean) |
| `Judge.lean`, `Project.lean` | Try a proof of another claim, an axiom, a missing or refusing checker, another program called `lake`, and a process that never ends. | [Tests/Judge.lean](../../../../Tests/Judge.lean), [Tests/Project.lean](../../../../Tests/Project.lean) |
| `Cli.lean`, `Show.lean`, `Certificate.lean` | Check every verdict in every output format and its exit code. Try file text that could be mistaken for answer text. | [Tests/Cli.lean](../../../../Tests/Cli.lean), [Tests/Show.lean](../../../../Tests/Show.lean) |

Compare pure model operations, parsers and rendered text directly for many inputs; they do not need the judge on every case.
Use the judge for proof acceptance and rejection, and command tests for final verdicts and exit codes.
The [memory claim reading](../../../../docs/readings/2026-12-26-memory-in-claim-files.md) and [Markdown reading](../../../../docs/readings/2026-12-27-markdown-report.md) show both kinds of attempts.

- If old behaviour should stay, build `origin/main` in another folder (`git clone . <folder>`, then `git -C <folder> checkout $(git rev-parse origin/main)` and `lake build` there). Compare both programs on the same claims, including text and exit codes.
- In the input of a `different` answer, a register that is not listed holds zero.
- If `RV32.lean`, `Claim.lean`, `Armv6M.lean` or `ArmClaim.lean` changed, try a certificate made by `origin/main`; check that `recheck` gives a verdict without crashing. A changed statement can require a new proof.
- For operating-system-specific code, call the function directly if possible (such as `windowsProgram`). Otherwise `gh workflow run check.yml --ref <branch>` runs Windows and macOS tests.

## 3. Record the reading

- Record what you tried, the counted number of cases, their outcome and what you did not look at.
- A useful sentence: “Compared 300 rendered claims with their inputs; all matched.” A useless one: “Checked the code, looks right.”
- See also the [model reading](../../../../docs/readings/2026-12-26-memory-in-the-model.md).
- Run `python3 tools/readings.py add "an AI agent (<model>)" "<what you checked and tried>"`; it names the page after the branch.
- Commit and push the reading page.

## If the file changes after the reading

A reading applies to exact file content. Any later change, including one made by a merge, needs another reading.

## If you repair a trusted file

You are now an author of that file, so your reading of it does not count. Say so and ask for another reader. Adding only a test does not make you an author of the trusted file.

## If you need to see whether tests notice a mistake

Run `python3 tools/plant_mistakes.py --only "<name>"`; it works in copies.

## If time runs out

Push what is settled and say which questions remain open. Without a pushed reading page, the reading is not recorded.
