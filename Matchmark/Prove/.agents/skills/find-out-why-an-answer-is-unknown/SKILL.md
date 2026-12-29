---
name: find-out-why-an-answer-is-unknown
description: Use when matchmark compare says unknown or takes too long and you need to find which search stage stops it before changing the search.
---

# Find out why an answer is unknown

## 1. Read the reason

Run `matchmark compare` with `--json`; the `reason` field says what stopped the answer.

| Reason | Where it comes from | Next step |
|---|---|---|
| No input meets the conditions, or the search found none; unsuitable return address | [Input.lean](../../../Input.lean), [ArmDifferent.lean](../../../ArmDifferent.lean), [ArmEquivalent.lean](../../../ArmEquivalent.lean) | Check assumptions and processor in the claim. |
| Arm code differs only if `sp` is not a multiple of four, or `lr` is not odd at the end | [ArmEquivalent.lean](../../../ArmEquivalent.lean), [ArmDifferent.lean](../../../ArmDifferent.lean) | Add the conditions that the reason names, if the code is called the way they say. |
| An instruction is outside the model or code has no return | [Input.lean](../../../Input.lean), [ArmDifferent.lean](../../../ArmDifferent.lean), [ArmEquivalent.lean](../../../ArmEquivalent.lean) | Inspect the word and processor against the model. |
| A load or store is not followed | [Input.lean](../../../Input.lean), [Memory.lean](../../../Sat/Memory.lean), [Plan.lean](../../../Sat/Plan.lean) | Compare its address with the claim: a part around all four bytes, `multipleOf` 4, and `apart` for a part that the code stores to and each other one at another register. [How it works](../../../../../docs/how-it-works.md#memory) lists what is not covered. |
| The search for a proof ended with an input that breaks a condition | [Prove.lean](../../../../Prove.lean), [Check.lean](../../../Sat/Check.lean) | Find out why the results are the same only under this condition. The solver gets no fact about `apart`. |
| Bytes of a `scratch` part have to be the same | [Prove.lean](../../../../Prove.lean), [Memory.lean](../../../Sat/Memory.lean) | They count because they may also be in the part that the reason names. If the two cannot overlap, add `apart` for them. |
| A run leaves code or exceeds the step limit | [Plan.lean](../../../Sat/Plan.lean), [Different.lean](../../../Different.lean) | Follow the reported input and path. |
| Too many paths or inputs need more steps | [Plan.lean](../../../Sat/Plan.lean), [Equivalent.lean](../../../Equivalent.lean) | Reduce branching and isolate the path. |
| Solver has no answer or cannot use a proof step | [Solve.lean](../../../Sat/Solve.lean) | Measure the solver and reduce the calculation. |
| Lean or export fails or runs out of time | [Workshop.lean](../../../Workshop.lean), [Prove.lean](../../../../Prove.lean) | Inspect the stage and its error. |
| Judge rejects or cannot finish | [Cli.lean](../../../../Cli.lean), [Judge.lean](../../../../Trusted/Judge.lean) | Inspect the judge reason and check the exact claim. |

A malformed claim may give `error` rather than `unknown`; [ClaimFile.lean](../../../../Trusted/ClaimFile.lean) reports its format and processor errors.

## 2. Check the claim

- Run `matchmark show <claim>` to inspect both sides and what is compared.
- Check whether `mayDiffer` excludes registers nobody needs and whether assumptions describe the intended inputs.
- Ask what an input would need to look like for the compared results to differ.

## 3. Reduce it

- Cut instructions from both sides while the same reason remains.
- Fix an input with an assumption, or allow other registers to differ so only the relevant result is compared.
- For claim-file syntax, see [claim-file.md](../../../../../docs/claim-file.md); an equality uses `register` and `equals`.
- Use `--fresh` and the same `--seconds` on every comparison.

## 4. Measure the stages

```sh
python3 tools/stages.py --seconds 120 -- .lake/build/bin/matchmark compare <claim> --fresh --seconds 40
```

| Program or stage | What a long run suggests |
|---|---|
| `lake build` | Lemmas are compiled on the first build of a version. |
| `cadical` | Solver search is hard; differently expressed calculations may need another fact. |
| `lean` | Lean is turning the solver's steps into a proof. |
| `leanexport` | Proof export is taking time. |
| `lake comparator` and its checkers | The judge is checking the exported proof. |

The tool reports sampled wall and processor time for processes lasting at least 0.8 seconds; short processes may be missed. The six checkers are described in [trusted base](../../../../../docs/trusted-base.md).
For a division example with measured solver times, see [bounded-results](../../../../../tasks/bounded-results.md).

## 5. Act on the result

- Run `python3 tools/tasks.py list` to find work that already covers the cause.
- If needed, make a task from [the template](../../../../../tasks/_template.md) with the smallest claim, or make the search change itself.

## If a kept proof answers instead of the search

Use `--fresh` to force a new search.

## If the computer is busy

Compare two versions side by side at the same moment; timings from separate busy periods are misleading.

## If the answer changes between runs

A time limit near the actual runtime can change the result. Repeat with a larger fixed limit before drawing a conclusion.
