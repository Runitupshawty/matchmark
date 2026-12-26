# Contributing

Thank you for helping. People and AI agents work here by the same rules, and [AGENTS.md](AGENTS.md)
has them: the layout, the commands, the task queue and what a verdict rests on.

## Things that help a lot

- **Real pairs of code.** Two versions of a small function where Matchmark says `unknown`, or takes
  too long, show what to work on next. [Open an issue][unknown] with the claim file.
- **Attempts to break it.** If you get a wrong `equivalent` or `different`, please report it
  [privately](SECURITY.md).
- **Tasks from the queue.** `python3 tools/tasks.py list` shows them. Each is meant for one sitting.
- **A second pair of eyes** on [`Matchmark/Trusted/`](Matchmark/Trusted), by people who know Lean or
  the processor.

[unknown]: https://github.com/Runitupshawty/matchmark/issues/new/choose

## Pull requests

- One change each. `tools/check.sh` has to pass, and GitHub runs the same checks.
- If you change a file that verdicts rest on, somebody who did not write it has to read it before it
  can be merged. The check `readings` fails until then.
- Work by an AI is welcome. Whoever opens the pull request answers for it.
- Do not copy text or tables from processor manuals. Link to them.
- Only offer code that you may give away. By opening a pull request you put it under the
  [Apache License 2.0](LICENSE), as its section 5 says.
