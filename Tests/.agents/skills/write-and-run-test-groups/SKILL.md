---
name: write-and-run-test-groups
description: Use when adding a test, running one group, or diagnosing a slow lake test.
---

# Write and run test groups

1.
Find the group closest to the behavior in [Tests](../../../); each `suite` has a name and a `run` action.
A check returns a `Result` from [Suite.lean](../../../Suite.lean); shared claims, proofs and `sideBySide` live in [Samples.lean](../../../Samples.lean).
Add a new group by defining a `Suite`, importing its file in [Main.lean](../../../Main.lean), and adding its `suite` to `suites`.
2.
Build before trusting output: `lake build --wfail Matchmark matchmark Tests tests`.
A failed build can leave an old executable behind.
Run the relevant groups with `lake test -- "command" "kept proofs"`, substituting their exact `name` values.
With no names, `lake test` runs all groups.
An unknown name reports the available names before anything runs.
3.
For a verdict, try to obtain a wrong one: supply a proof or input for a different claim, change the claim or certificate, and check that the judge refuses it.
[Cli.lean](../../../Cli.lean) has examples.
Put solver and judge calls in `sideBySide` and use small cases with generous time limits.
4.
Check that the new test detects its intended mistake: temporarily introduce that mistake, rebuild and run the group, confirm that the named check fails, then restore the implementation and rerun it.
Do not retain the mistake.

A long list of cases can exceed Lean's recursion limit: put the cases in [data](../../../data/) and read them as [Show.lean](../../../Show.lean) does.
Write `check label (!x)` with parentheses.
In [NoVerdict.lean](../../../NoVerdict.lean), a new structure field changed the goal; `change Returns onceEndless.left [] _ 0 _ at ha` restores the lemma’s form before the case split.
