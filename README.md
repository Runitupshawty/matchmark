# Matchmark

Do these two pieces of machine code do the same thing? Matchmark answers with a proof, with an
input that shows the difference, or with an honest "unknown".

**Status: early foundation.** The processor model and the exact meaning of each answer are in
place. The command-line tool is being built now, so there is nothing to install yet.

## The three answers

| Answer | What it means | What you get |
|---|---|---|
| `equivalent` | For every input you said matters, both pieces of code return to the same place with the same results | A proof you can recheck without trusting Matchmark |
| `different` | There is an input on which they disagree | That input, and a proof that they disagree on it |
| `unknown` | Neither was proved | The reason |

`equivalent` is never a guess and never "all our tests passed". Lean's proof checker has to accept
a proof of the exact statement, or the answer is `unknown`.

## Why

Rewriting old firmware, optimizing a routine or changing compilers always raises the same question:
does the new code still do exactly what the old code did? Testing can only try some inputs. A proof
covers all of them.

A *match mark* is the line a mechanic scribes across two parts before taking them apart, so that
they go back together exactly as they were.

## Working on it

People and AI agents are both welcome. Start with [AGENTS.md](AGENTS.md): it explains the task
queue, the one check command and which files a verdict rests on.

You need [elan](https://github.com/leanprover/elan), the Lean version manager. It fetches the right
Lean version by itself:

```sh
lake build
lake test
```

## Licence

[Apache License 2.0](LICENSE). Copyright 2026 The Matchmark Authors.
