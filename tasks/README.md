# Tasks

A task is one change a worker can finish and check in one sitting. Name the
files it touches, give one command to check the result, and write a **Done when**
list that a stranger can verify. Link to the document that explains why the
change is needed. Split larger work into small or medium tasks.

Copy `_template.md` to `tasks/<id>.md`. An id is lowercase letters or digits
in words separated by hyphens, such as `decode-branches`. Files beginning
with `_` and this README are not tasks. Fill in every header field:

- `title`: what to do, as an instruction of at most 70 characters.
- `milestone`: a whole number; earlier milestones come first.
- `order`: a whole number; lower numbers come first within a milestone.
- `status`: `open`, `blocked`, or `done`. Name an external blocker in the Goal, because the issue shows it.
- `needs`: comma-separated task ids, or empty. All must be done first.
- `size`: `small` or `medium`.
- `touches`: comma-separated paths to the files the change concerns.
- `check`: one command that verifies the change.

An open task is **ready** when its prerequisites are done and no remote
`task/<id>` branch exists. That branch means it is **taken**. So does an open
pull request from a branch of that name in a fork, and the oldest one counts
if there are several. An open task
whose prerequisites are unfinished is **waiting**. A taken task is
**finished** when its own branch marks it as done. If it changes trusted code,
it then waits for [a reader](../AGENTS.md#reading-trusted-code) who did not
write it. The branch's last commit age is an approximation of when it last
moved: Git does not record remote branch update times.

Run these commands from the repository root:

```sh
python3 tools/tasks.py list                 # queue grouped by milestone
python3 tools/tasks.py next                 # a reading that is needed, or the first ready task
python3 tools/tasks.py next --no-reading    # the first ready task
python3 tools/tasks.py show <id>            # task and earlier attempts
python3 tools/tasks.py claim <id>           # atomically take it on origin
python3 tools/tasks.py read <id>            # atomically take the reading of finished work
python3 tools/tasks.py done <id>            # edit status; commit with your work
python3 tools/tasks.py release <id>         # save committed work and free claim
python3 tools/tasks.py check                # validate working-tree task files
```

`list` and `next` accept `--json`. They normally fetch and read `origin/main`;
`--here` reads local files without fetching or checking remote claims. `show`
also accepts `--here`. `claim --here` uses local task files but still needs
origin to claim. A claim needs a clean tree and creates `task/<id>` from
`origin/main` unless already on that branch. If another worker wins the push,
try the next task. To release, commit your work on that branch first. Release
copies it to `attempt/<id>-<n>` before deleting the claim, and refuses to delete
a claim that changed during the operation. To continue an earlier attempt,
claim the task and merge `origin/attempt/<id>-<n>`.

A reading that brought no result within a day is offered again. A claim whose
last commit is more than a day old has probably been abandoned.
Free it by switching to its branch and releasing it from there:
`git fetch && git switch task/<id> && python3 tools/tasks.py release <id>`.

In a clone of [a fork](../CONTRIBUTING.md#from-a-fork), the remote `upstream` has
the queue. The tool reads tasks, claims and attempts from there and makes its
own branches in the fork. It asks GitHub for the pull requests from forks, which
needs no login. If GitHub does not answer, it says so and goes on without them.

Exit codes are 0 for success, 1 for an unavailable action or empty queue, 2
for bad usage or task files, and 3 for a lost claim race. `--here` cannot
report remote claims, readings or attempts while offline.
