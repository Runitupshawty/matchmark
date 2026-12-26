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

Only Lean itself and the files in `Matchmark/Trusted/`. Everything else, above all the proof search
in `Matchmark/Prove/`, may be wrong without making a verdict wrong. Keep it that way:

- `Matchmark/Trusted/` imports only Lean and itself, and stays small enough to read in one sitting.
- A change there needs a second reader, a person or an agent that did not write it. The pull
  request says who read it and what they checked.

## Layout

| Path | What it holds |
|---|---|
| `Matchmark/Trusted/` | The processor model, the meaning of the verdicts, the statement writer, the judge |
| `Matchmark/Prove/` | The search for proofs and for inputs that show a difference |
| `Main.lean` | The `matchmark` command |
| `Tests/` | The tests that `lake test` runs |
| `examples/` | Pairs of code with a known answer |
| `docs/` | How it works, what is trusted, the roadmap, decisions and research |
| `tasks/` | The work queue, one file per task |
| `tools/` | The check command and the queue tool |

## Commands

```sh
lake build        # build the library and the command
lake test         # run the tests
tools/check.sh    # everything GitHub checks; run it before you push
```

The Lean version is pinned in `lean-toolchain`. The project depends on nothing but Lean.

## "Do the next task"

1. `python3 tools/tasks.py next` shows the first task that is ready and that nobody has taken.
2. `python3 tools/tasks.py claim <id>` takes it by pushing the branch `task/<id>`. Only one worker
   can do that, so two workers never get the same task.
3. Read the task file. It names the files, what "done" means and how to check it. Do that task and
   nothing else.
4. `tools/check.sh` has to pass.
5. `python3 tools/tasks.py done <id>` marks the task done. Commit, push and open a pull request
   that merges itself once the checks are green.
6. New work you found becomes a new task file in the same pull request, not a longer pull request.
7. If you cannot finish, write what you learned under "Notes" in the task file, push the branch and
   run `python3 tools/tasks.py release <id>`.

## Writing code and text

- New behaviour comes with a test that fails without it. For anything that gives a verdict, add a
  test that tries to get a wrong one.
- No `sorry`, no new `axiom`, no `native_decide` and no `unsafe` in `Matchmark/`.
- Plain English everywhere. Explain a technical word the first time it appears.
- Say what is not covered as clearly as what is. "Tested" is not "proved"; use the right word.
- Facts about other projects, processors and papers carry a link to the source.
