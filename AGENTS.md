# Working on Matchmark

Matchmark takes two pieces of machine code and a statement of which inputs matter. It answers
`equivalent`, `different` or `unknown`. The first two always come with a proof that Lean's kernel
has checked.

This file is for everyone who works here, human or AI. Codex reads it by itself and `CLAUDE.md`
points to it.

## The rule behind everything

A wrong `equivalent` is the worst thing this project can produce. So:

- `equivalent` and `different` are given only when `lake comparator` has accepted a proof of the
  exact statement, using no axioms except Lean's three standard ones (`propext`, `Quot.sound`,
  `Classical.choice`).
- Everything else is `unknown`, with the reason. A timeout, a crash, an instruction the model does
  not cover and a solver that merely says "yes" are all `unknown`.

## What a verdict rests on

Lean itself, the files in `Matchmark/Trusted/`, and the few lines of `Matchmark/Cli.lean` and
`Matchmark/Certificate.lean` that pass on what the judge decided. Everything else, above all the
proof search in `Matchmark/Prove/`, may be wrong without making a verdict wrong. Keep it that way:

- `Matchmark/Trusted/` imports only Lean and itself, and stays small enough to read in one sitting.
- A change to any of these lines needs a second reader, a person or an agent that did not write it.
  The pull request says who read it and what they checked.

## Layout

| Path | What it holds |
|---|---|
| `Matchmark/Trusted/` | The processor model, the meaning of the verdicts, the statement writer, the judge |
| `Matchmark/Prove/` | The search for proofs and for inputs that show a difference |
| `Matchmark/*.lean` | The `matchmark` command, certificates, and claims in words |
| `Tests/` | The tests that `lake test` runs |
| `examples/` | Pairs of code with a known answer |
| `docs/` | How it works, what is trusted, the roadmap, decisions and research |
| `tasks/` | The work queue, one file per task |
| `tools/` | The check command, the queue tool and the audit of the trusted code |

## Commands

```sh
lake build                          # build the library and the command
lake test                           # run the tests
tools/check.sh                      # everything GitHub checks; run it before you push
tools/check.sh links tasks          # only the checks with these names
python3 tools/examples.py record    # write down the answers in examples/ after they changed
```

The Lean version is pinned in `lean-toolchain`. The project depends on nothing but Lean.

## "Do the next task"

You are finished when your pull request is merged, not when you have a plan, a finding or a first
part. A task often takes an hour or more, and there is nobody to ask: what it leaves open, you decide,
and you say in the pull request what you decided and why.

1. `python3 tools/tasks.py next` shows the first task that is ready and that nobody has taken.
2. `python3 tools/tasks.py claim <id>` takes it by pushing the branch `task/<id>`. Only one worker
   can do that, so two workers never get the same task.
3. Read the task file. It names the files, what "done" means and how to check it. Do that task and
   nothing else.
4. `tools/check.sh` has to pass.
5. `python3 tools/tasks.py done <id>` marks the task done. Commit, push and open a pull request.
   `gh pr merge --auto --squash` merges it by itself once the checks are green.
6. Stay until it is merged: `gh pr checks --watch`. If a check fails or the branch conflicts with
   `main`, merge `origin/main` into it, repair it and push.
7. New work you found becomes a new task file in the same pull request, not a longer pull request. If
   the task itself is too much for one pull request, hand in a part that is of use without the rest:
   cut the task file down to it, put the rest into a new one, and let the tasks that need it name that.
8. Give a task back only if nobody could finish it now, for example because a tool is not to be had or
   you are at your limit. That it is hard, or that something in it is unclear or wrong, is no reason.
   Write what you learned under "Notes" in the task file, commit, and run
   `python3 tools/tasks.py release <id>`. It keeps your work as the branch `attempt/<id>-<n>`.

## Writing code and text

- New behaviour comes with a test that fails without it. For anything that gives a verdict, add a
  test that tries to get a wrong one.
- No `sorry`, no new `axiom` and no `native_decide` in `Matchmark/`. In `Matchmark/Trusted/` also no
  `unsafe`, `partial`, `opaque`, `implemented_by`, `extern` or `csimp`. `tools/audit.lean` checks it.
- A file that `include_str` reads has to be imported as well or stand in `lakefile.toml`. Otherwise
  Lake does not notice when it changes.
- Plain English everywhere. Explain a technical word the first time it appears.
- Say what is not covered as clearly as what is. "Tested" is not "proved"; use the right word.
- Facts about other projects, processors and papers carry a link to the source.
