# Contributing

People and AI agents are welcome, and the same rules hold for both. [AGENTS.md](AGENTS.md) has them: the layout, the
commands, the task queue and what a verdict rests on. The [code of conduct](CODE_OF_CONDUCT.md) says how people treat
each other here.

## Things that help a lot

- **Real pairs of code.** Two versions of a small function for which Matchmark says `unknown` or takes too long.
  [Open an issue][unknown] with the claim file.
- **Attempts to break it.** Please report a wrong `equivalent` or `different` [privately](SECURITY.md).
- **A processor that is missing.** [Adding a processor](docs/adding-a-processor.md) has the steps. It starts with a page
  about the processor, which needs no knowledge of Lean.
- **A task.** Each open one is an [issue][issues] under its [milestone][milestones]. The label
  [`status: ready`][ready] means that nothing is in its way and nobody works on it.
  [`good first issue`][first] marks tasks that need no Lean. Each is meant for one sitting, and you can take one
  [from a fork](#from-a-fork).
- **A second pair of eyes** on [`Matchmark/Trusted/`](Matchmark/Trusted), by people who know Lean or the processor.
  Changes there [wait for a reader](AGENTS.md#reading-trusted-code). Say in a review of the pull request what you
  checked and tried, and it is written down with your name.

[unknown]: https://github.com/Runitupshawty/matchmark/issues/new/choose
[issues]: https://github.com/Runitupshawty/matchmark/issues
[milestones]: https://github.com/Runitupshawty/matchmark/milestones
[ready]: https://github.com/Runitupshawty/matchmark/issues?q=is%3Aopen%20label%3A%22status%3A%20ready%22
[first]: https://github.com/Runitupshawty/matchmark/contribute

## From a fork

Everybody can take a task. It needs Git, Python 3 as the command `python3`, and
[elan](https://github.com/leanprover/elan), which fetches Lean, as for [a build from the
source](README.md#build-it-from-the-source). On Windows, use Git Bash. [GitHub's command `gh`](https://cli.github.com)
makes a fork of the repository and a clone of the fork:

```sh
gh repo fork Runitupshawty/matchmark --clone
cd matchmark
python3 tools/tasks.py list          # what is ready, and what others work on
python3 tools/tasks.py claim <id>    # make the branch task/<id> in your fork
```

If you made the fork without `gh`, tell your clone where the queue is:
`git remote add upstream https://github.com/Runitupshawty/matchmark`.

1. `claim` prints a command that opens a draft pull request. Run it before you start, because the pull request is what
   tells others that the task is taken. If there are two for one task, the older one counts.
2. Do what the task file says, until `tools/check.sh` passes. If something is unclear, ask in the task's issue.
   [AGENTS.md](AGENTS.md) has the layout of the code and the rules for code and text. An AI agent can do the task for
   you: ask it to read AGENTS.md and this file.
3. Mark the task as done with `python3 tools/tasks.py done <id>`, commit and push. Say in the pull request what changes
   and how you checked it, and mark it as ready for review with `gh pr ready`. New work that you find becomes a new file
   in `tasks/`.
4. Somebody with the right to push looks at it, starts GitHub's checks if this is your first pull request here, and
   merges it.

If you stop, run `python3 tools/tasks.py release <id>`. That keeps your work in your fork and closes the pull request,
so that the task is free again. Note in the pull request what you tried and what stopped you.

## Tasks and issues

A task is a file in [`tasks/`](tasks/README.md). Its issue, the milestones and the labels are written from the files by
[`tools/issues.py`](tools/issues.py) after every change on `main`. To change a task, change its file. The issue is the
place for questions about it.

## Pull requests

- One change each. `tools/check.sh` has to pass, and GitHub runs the same checks.
- If you change a file that verdicts rest on, somebody who did not write it has to read it before it can be merged. The
  check `readings` fails until then.
- Work by an AI is welcome. Whoever opens the pull request answers for it.
- Do not copy text or tables from processor manuals. Link to them.
- Only offer code that you may give away. By opening a pull request you put it under the
  [Apache License 2.0](LICENSE), as its section 5 says.

## Releases

A release is a tag on a commit of `main`. Making one needs the right to push.

1. Raise the version in `lakefile.toml` and in the test of `--version` in `Tests/Cli.lean`, and merge that.
2. Wait until GitHub's checks have passed for that commit. Then give it a tag and push the tag:
   `git tag v0.2.0 <commit>` and `git push origin v0.2.0`.
3. The [release workflow](.github/workflows/release.yml) builds the program on each system, tries it, and publishes it
   with checksums and with notes from the pull requests. At the end it installs the release on each system with the
   command from the README.
