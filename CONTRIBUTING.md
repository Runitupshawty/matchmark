# Contributing

Thank you for helping. People and AI agents work here by the same rules, and [AGENTS.md](AGENTS.md)
has them: the layout, the commands, the task queue and what a verdict rests on.

## Things that help a lot

- **Real pairs of code.** Two versions of a small function where Matchmark says `unknown`, or takes
  too long, show what to work on next. [Open an issue][unknown] with the claim file.
- **Attempts to break it.** If you get a wrong `equivalent` or `different`, please report it
  [privately](SECURITY.md).
- **A processor that is missing.** [Adding a processor](docs/adding-a-processor.md) has the steps. The first
  one is a page about the processor, for which nobody has to know Lean.
- **Tasks from the queue.** `python3 tools/tasks.py list` shows them. Each is meant for one sitting, and
  you can take one [from a fork](#from-a-fork).
- **A second pair of eyes** on [`Matchmark/Trusted/`](Matchmark/Trusted), by people who know Lean or
  the processor. Changes there [wait for a reader](AGENTS.md#reading-trusted-code). Say in a review of the
  pull request what you checked and tried, and it is written down with your name.

[unknown]: https://github.com/Runitupshawty/matchmark/issues/new/choose

## From a fork

Everybody can take a task. [GitHub's command `gh`](https://cli.github.com) makes a fork and a clone of it:

```sh
gh repo fork Runitupshawty/matchmark --clone
cd matchmark
python3 tools/tasks.py list          # what is ready, and what others work on
python3 tools/tasks.py claim <id>    # make the branch task/<id> in your fork
```

If you made the fork without `gh`, tell your clone where the queue is:
`git remote add upstream https://github.com/Runitupshawty/matchmark`.

1. `claim` prints a command that opens a draft pull request. Run it before you start, because the pull
   request is what tells others that the task is taken. If there are two for one task, the older one counts.
2. Do the task as [AGENTS.md](AGENTS.md#do-the-next-task) describes it. An AI agent can do it for you: ask it
   to read AGENTS.md and this file and to do the task.
3. When it is done, push. Say in the pull request what changes and how you checked it, and mark it as ready
   for review with `gh pr ready`.
4. Somebody with the right to push looks at it, starts GitHub's checks if this is your first pull request
   here, and merges it.

If you stop, run `python3 tools/tasks.py release <id>`. That keeps your work in your fork and closes the pull
request, so that the task is free again. Say in the pull request what you learned.

## Pull requests

- One change each. `tools/check.sh` has to pass, and GitHub runs the same checks.
- If you change a file that verdicts rest on, somebody who did not write it has to read it before it
  can be merged. The check `readings` fails until then.
- Work by an AI is welcome. Whoever opens the pull request answers for it.
- Do not copy text or tables from processor manuals. Link to them.
- Only offer code that you may give away. By opening a pull request you put it under the
  [Apache License 2.0](LICENSE), as its section 5 says.
