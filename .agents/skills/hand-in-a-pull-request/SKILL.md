---
name: hand-in-a-pull-request
description: "Use when you are done with a change and want it merged: checks, the pull request, a failed check, a conflict with main."
---

# Hand in a pull request

Follow [AGENTS.md](../../../AGENTS.md) for the queue and trusted-code readings.
Without push access, follow [From a fork](../../../CONTRIBUTING.md#from-a-fork).

## 1. Check your change

Run the part most likely to catch a mistake first; the script builds before checking.

| You changed | Run first |
|---|---|
| Lean code or tests | `tools/check.sh tests` |
| An example or its answer | `tools/check.sh examples` |
| A Python tool | `tools/check.sh tools` |
| Markdown links | `tools/check.sh links` |
| A task | `tools/check.sh tasks` |
| A skill | `tools/check.sh skills` |
| Trusted code | `tools/check.sh audit kernel readings` |

Then run all checks. It takes three to six minutes on a fast computer:

```sh
tools/check.sh
```

## 2. Close the task

- For a queue task only, run `python3 tools/tasks.py done <id>`.
- Commit and push.

## 3. Open the pull request

- If no pull request exists yet, open one with `gh pr create`.
- Under **What changes**, say what changed and why, for example: “Run only the requested test groups so a small check finishes sooner.”
- Under **How it was checked**, name the commands and outcomes, for example: “`tools/check.sh` passed on this branch.”
- Explain decisions and what is not covered.
- If a description gives a number, identify the run that measured it.
- With merge rights, set `gh pr merge --auto --squash`; otherwise follow the fork guide.

## If a check on GitHub fails

- `gh pr checks <number>` shows the job; `gh run view --job <id> --log` shows its output. Find `FAILED` or `FAIL`.
- If only `readings` fails, another worker reads the trusted change.
- If it says that Lean could not be downloaded, start the failed jobs again: `gh run rerun <run> --failed`.
- Otherwise fix the cause, check, commit and push; follow the checks until merged.

## If the branch conflicts with main

Merge `origin/main`, resolve conflicts, check and push.
A branch based on another branch can conflict after its pull request is squash merged.
First merge the last commit of that merged branch.
If an ordinary merge with main still conflicts despite the same changes, use that commit as the base:

```sh
tree=$(git merge-tree --write-tree --merge-base=<last-commit-of-merged-branch> HEAD origin/main) || exit 1
commit=$(git commit-tree "$tree" -p HEAD -p origin/main -m "Merge main into <branch>") || exit 1
git merge --ff-only "$commit"
git diff --stat origin/main HEAD
```

Inspect the diff and resolve unexpected changes before pushing.

## After the merge

Look at the run on `main`; changes that passed separately can fail together.
Investigate a failure and make a follow-up fix.
