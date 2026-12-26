# 6. The work queue lives in the repository

*Decided on 25 December 2026.*

Tasks are files in [`tasks/`](../../tasks/README.md), one for each, and `tools/tasks.py` hands them
out. A worker takes a task by pushing the branch `task/<id>`. GitHub's issues are for reports and
questions from people.

## Why

- Workers are often AI agents that start with no memory. They need the task, the reasons and the
  code in one place, in the same version.
- Git accepts a new branch only once, so two workers can never take the same task. No server and no
  bot is needed for that.
- A change to the plan is reviewed like a change to the code, and it stays in the history.

## What it costs

People who are used to issues have to learn one small tool. The README of the folder explains it.

## What would change the decision

More people than agents working here.
