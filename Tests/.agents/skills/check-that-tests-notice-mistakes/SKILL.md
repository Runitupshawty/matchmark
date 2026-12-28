---
name: check-that-tests-notice-mistakes
description: "Use when you want to know whether the tests notice a mistake: after a change to the model, claims, search or output, or when reading someone else's change."
---

# Check that tests notice mistakes

## 1. Choose a way

| Changed file | How to plant a mistake |
|---|---|
| Model, claims, statement writer or claim files | Use `tools/plant_mistakes.py`; it works in copies. |
| `Cli.lean`, `Show.lean`, `Certificate.lean`, `Judge.lean`, `Project.lean`, `Matchmark/Prove/` or Python tools | Plant one by hand in a clean committed checkout. |

Choose one mistake for each decision: reverse a comparison, shift a limit, omit a case, swap sides or read a signed number as unsigned. Avoid many variants of the same decision.

## 2. Run one existing entry

- Find exact names in the five lists in [plant_mistakes.py](../../../../tools/plant_mistakes.py).
- Choose the entries for the file you changed. The full list runs weekly on GitHub.

```sh
python3 tools/plant_mistakes.py --only "memory read becomes write"
```

Repeat `--only` to run several entries, one after the other.

## 3. Add an entry

Choose `MISTAKES` for RV32, `ARM_MODEL_MISTAKES` for the Arm model, `ARM_MISTAKES` for Arm claims and their writer, `MEMORY_CLAIM_MISTAKES` for memory claims and their writer, or `FILE_MISTAKES` for claim files.
The old text must occur exactly once, and the changed file must compile.
Name the error so its effect is clear. For example, a model entry is:

```python
('subtract adds', '| .sub, a, b => a - b', '| .sub, a, b => a + b'),
```

Run the new entry and inspect which check noticed it.

## 4. Plant one by hand

- Commit the work first and confirm the checkout is clean.
- If another check is still running in the checkout, use a second copy.
- Change one place and build; a failed build is not a noticed mistake.
- If the mistake breaks a proof in `Tests/`, no test group can run. Take the proof out for the trial: `Tests/Compressed.lean` holds only proofs, so empty the file.
- Run the relevant test group and record the failing check.
- Restore the change, rerun the group, and confirm `git diff` is empty.

| File | Group |
|---|---|
| `Show.lean` | `text for people` |
| `Cli.lean`, `Certificate.lean` | `command` |
| `Judge.lean` | `judge` |
| `Project.lean` | `project folder` |
| `Matchmark/Prove/Kept.lean` | `kept proofs` |

## 5. Interpret the result

| Result | Next step |
|---|---|
| Noticed | Identify the check and whether it was the expected one. |
| Not noticed | Add a test, or explain why the change has no observable effect. |
| Build fails | This says nothing about the tests; choose a compiling mutation. |
| Search returns `unknown` | A test expecting a proof can notice a lost proof in `Matchmark/Prove/`. |

## If the code does not run on this operating system

Tests here cannot notice that mistake. Say so, or run the tests on the other system.

## If a changed line was used by an entry

Its old text may no longer match. Run the affected entries for that file.

## If a script plants many mistakes in the checkout

Restore the original files on interruption as well as normal completion.

## If the run takes long

Expect some seconds for each entry, and more on a busy machine.
If others work on the same machine, start the entries one at a time so that their checks get a turn.
