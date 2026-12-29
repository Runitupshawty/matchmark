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

Lean itself, the files in `Matchmark/Trusted/`, the few lines of `Matchmark/Cli.lean` and
`Matchmark/Certificate.lean` that pass on what the judge decided, and `Matchmark/Show.lean`, which says
in words what that was about. Everything else, above all the proof search in `Matchmark/Prove/`, may be
wrong without making a verdict wrong. Keep it that way:

- `Matchmark/Trusted/` imports only Lean and itself, and stays small enough to read in one sitting.
- A change to these files is merged only after somebody who did not write it, a person or an agent,
  [has read it](#reading-trusted-code). [`docs/readings/`](docs/readings/README.md) says who read which
  version, and `tools/check.sh readings` fails as long as a change is not there.

## Layout

| Path | What it holds |
|---|---|
| `Matchmark/Trusted/` | The processor model, the meaning of the verdicts, the statement writer, the judge |
| `Matchmark/Prove/` | The search for proofs and for inputs that show a difference |
| `Matchmark/*.lean` | The `matchmark` command, certificates, and claims in words |
| `Tests/` | The tests that `lake test` runs |
| `.agents/skills/` | Guides for specific jobs |
| `examples/` | Pairs of code with a known answer |
| `docs/` | How it works, what is trusted, the design, the roadmap and research |
| `tasks/` | The work queue, one file per task. `tools/issues.py` writes the issues on GitHub from it |
| `tools/` | The check command, the queue tool, and the audit and the readings of the trusted code |

## Skills

Read the skill before starting its job. If it is wrong or misses something that cost you time, repair it in the same pull request.

| Job | Skill |
|---|---|
| Hand in a pull request | [hand-in-a-pull-request](.agents/skills/hand-in-a-pull-request/SKILL.md) |
| Add instructions to a model | [add-instructions-to-a-model](Matchmark/.agents/skills/add-instructions-to-a-model/SKILL.md) |
| Check that tests notice mistakes | [check-that-tests-notice-mistakes](Tests/.agents/skills/check-that-tests-notice-mistakes/SKILL.md) |
| Read trusted code | [read-trusted-code](Matchmark/.agents/skills/read-trusted-code/SKILL.md) |
| Write and run tests | [write-and-run-test-groups](Tests/.agents/skills/write-and-run-test-groups/SKILL.md) |
| Find why an answer is unknown | [find-out-why-an-answer-is-unknown](Matchmark/Prove/.agents/skills/find-out-why-an-answer-is-unknown/SKILL.md) |
| Extend proof search | [extend-the-proof-search](Matchmark/Prove/.agents/skills/extend-the-proof-search/SKILL.md) |
| Add or change an example | [add-an-example](examples/.agents/skills/add-an-example/SKILL.md) |
| Measure compiler pairs | [measure-compiler-pairs](benchmarks/.agents/skills/measure-compiler-pairs/SKILL.md) |
| Split work into tasks | [split-work-into-tasks](tasks/.agents/skills/split-work-into-tasks/SKILL.md) |

For a processor that is missing, [adding a processor](docs/adding-a-processor.md) has the steps.

## Commands

```sh
lake build                          # build the library and the command
lake test                           # run the tests
lake test -- "command" "kept proofs" # run only these groups
lake test -- --part 1/4             # run only the first of the four parts of the tests
tools/check.sh                      # everything GitHub checks; run it before you push
tools/check.sh links tasks          # only the checks with these names
python3 tools/examples.py record    # write down the answers in examples/ after they changed
```

Run `lake build` before you use the command. A folder that somebody worked in before you can still hold
an older build, and its answers say nothing about the code you see.

The Lean version is pinned in `lean-toolchain`. The project depends on nothing but Lean.

## "Do the next task"

You are finished when your pull request is merged, not when you have a plan, a finding or a first
part. A task often takes an hour or more. What it leaves open, you decide, and you say in the pull
request what you decided and why.

1. `python3 tools/tasks.py next` shows what comes next: a [reading](#reading-trusted-code) of
   finished work, or the first task that is ready and that nobody has taken.
2. `python3 tools/tasks.py claim <id>` takes the task by pushing the branch `task/<id>`. Only one
   worker can do that, so two workers never get the same task. It also switches your folder to this
   branch. If others work in the same folder, make a copy of your own first: a clone or a Git worktree.
   If you may not push here, take it [from a fork](CONTRIBUTING.md#from-a-fork).
3. Read the task file. It names the files, what "done" means and how to check it. Do that task and
   nothing else.
4. `tools/check.sh` has to pass. If you changed trusted files, `readings` still fails. That is right:
   another worker does the reading.
5. `python3 tools/tasks.py done <id>` marks the task done. Commit, push and open a pull request.
   `gh pr merge --auto --squash` merges it by itself once the checks are green.
6. Stay until it is merged, or until only `readings` fails: `gh pr checks --watch`. If another check
   fails or the branch conflicts with `main`, merge `origin/main` into it, repair it and push.
7. New work you found becomes a new task file in the same pull request, not a longer pull request. If
   the task itself is too much for one pull request, hand in a part that is of use without the rest:
   cut the task file down to it, put the rest into a new one, and let the tasks that need it name that.
8. Give a task back only if nobody could finish it now, for example because a tool is not to be had or
   you are at your limit. That it is hard, or that something in it is unclear or wrong, is no reason.
   Write what you learned under "Notes" in the task file, commit, and run
   `python3 tools/tasks.py release <id>`. It keeps your work as the branch `attempt/<id>-<n>`.

## Reading trusted code

1. `python3 tools/tasks.py read <id>` takes the reading and switches to a copy of the branch. Never
   read what you wrote yourself. A change that is not from the queue, or that comes from a fork, you get with
   `gh pr checkout <number>`.
2. Read what changed in the trusted files, with the command that the tool prints, and as much around
   it as you need to understand it. Does each line do what the documents say? Which claim could get
   a wrong `equivalent` or `different` now? Try that, and keep a good attempt as a test.
3. If something has to change, change it, push it and say why in a comment on the pull request. Then
   you are an author too, and the next worker reads it again.
4. If the trusted files are right as they are, write that down with
   `python3 tools/readings.py add "an AI agent (<model>)" "<what you checked and tried>"`. Commit, push
   and stay until it is merged, as in step 6 above. Do the same for somebody who may not push and says in a
   review what they checked and tried.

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
- Pages, task files, issues and release notes state what is, like the reference pages of a finished project:
  - No dates of decisions, no "so far", "for now", "today" or "not yet", and no story of how something came about.
  - No open questions. What a task leaves open is decided in its pull request, and the page states the result.
  - No reasons for the project's own steps. A reason stays where a reader needs it to use, trust or extend the
    software.
  - Limits are plain facts, such as "Not covered: calls."
