---
name: hand-in-a-pull-request
description: Use when checks are finished and you need to open, fix, or merge a pull request.
---

# Hand in a pull request

Follow [AGENTS.md](../../../AGENTS.md) for the queue and trusted-code readings.
If you cannot push to the repository, use [From a fork](../../../CONTRIBUTING.md#from-a-fork).

1.
Run the parts most likely to catch the change first: `tools/check.sh tests` for Lean behavior and tests; `examples` for example answers; `tools` for Python tools; `links` for Markdown links; `tasks` for queue files; `skills` for skill files; `audit kernel readings` for trusted code.
The script builds first.
Then run `tools/check.sh` with no names; it takes several minutes.
2.
For a queue task, run `python3 tools/tasks.py done <id>`.
Commit and push the branch; if no pull request exists yet, open one with `gh pr create`.
Say what changed, the commands run and their results, decisions made, and what is not covered.
Do not claim a measurement that was not made on this branch.
3.
If you have merge rights, set `gh pr merge --auto --squash`; otherwise follow the fork guide for review and merging.
Check `gh pr checks`; for a failed job use `gh run view --job <id> --log` and find the `FAILED` or `FAIL` lines, then fix the cause, check, commit and push.
Merge `origin/main` into the branch and resolve conflicts when needed.
If only `readings` fails, another worker reads the trusted change; otherwise follow the checks until merged.
4.
A branch based on another branch can conflict after that pull request is squash merged: the merge has a new commit.
First merge the last commit of that merged branch.
If the ordinary merge with main then conflicts despite the same changes, use that commit as the base, stopping if the tree command reports a conflict:

   ```sh
   tree=$(git merge-tree --write-tree --merge-base=<last-commit-of-merged-branch> HEAD origin/main) || exit 1
   commit=$(git commit-tree "$tree" -p HEAD -p origin/main -m "Merge main into <branch>") || exit 1
   git merge --ff-only "$commit"
   git diff --stat origin/main HEAD
   ```

   Inspect the resulting diff and resolve any unexpected changes before pushing.
5.
Look at the run on `main` after the merge: changes that passed separately can fail together.
Investigate a failure and make a follow-up fix.
