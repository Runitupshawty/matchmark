---
name: write-and-run-test-groups
description: Use when you add a test or a test group, want to run one group instead of the slow lake test, or do not know why a test fails.
---

# Write and run test groups

## 1. Choose a group

Find the behavior in [Tests](../../../) and add the check to its closest group.
[Suite.lean](../../../Suite.lean) defines `Suite`, `Result` and `check`.
[Samples.lean](../../../Samples.lean) holds shared claims, proofs and `sideBySide`.

A small group, adapted from [Decode.lean](../../../Decode.lean):

```lean
def suite : Suite where
  name := "decode"
  run _ := return .all [
    check "return" (decode 0x00008067#32 = some .ret),
    check "zero is not an instruction" (decode 0x00000000#32 = none)]
```

Write `run _ :=`. The checks are then worked out when the group runs, side by side with the other groups.

For a new group, define its `suite` in a `Tests/*.lean` file.
Import that file in [Main.lean](../../../Main.lean).
Add its `suite` to one of the `parts` there; GitHub runs each part on another computer.

## 2. Run the group

Build before trusting output; a failed build can leave an old executable behind.

```sh
lake build --wfail Matchmark matchmark Tests tests
```

Substitute exact suite names to run only those groups:

```sh
lake test -- "command" "kept proofs"
```

Without names, `lake test` runs all groups. `lake test -- --part 1/4` runs the first of the four parts.
An unknown name lists the available names before anything runs.

## 3. Try to get a wrong verdict

Supply a proof or input for another claim, or change a claim or certificate.
Check that the judge refuses it; [Cli.lean](../../../Cli.lean) shows examples.
Put solver and judge calls in `sideBySide`; use small cases and generous time limits.

## 4. Check that the test notices

- Temporarily plant the mistake the test is meant to catch.
- Rebuild and run its group; confirm that the named check fails.
- Restore the implementation and rerun the group.

## If Lean reaches its recursion limit

Put long case lists in [data](../../../data/) and read them as [Show.lean](../../../Show.lean) does.
Write `check label (!x)` with parentheses.
