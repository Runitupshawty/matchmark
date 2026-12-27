# Matchmark

Do these two pieces of machine code do the same thing? Matchmark answers with a proof, with an
input that shows the difference, or with an honest "unknown".

**Where this is going:** any function, of any program, for any processor. You point Matchmark at the old
build and the new one, and it tells you about every function that changed. [The roadmap](docs/roadmap.md) is
the way there, in steps that are each of use by themselves. [You can help](CONTRIBUTING.md) with all of them.

**Status: early foundation.** It works for short pieces of RISC-V code (RV32I, also with the 16-bit
instructions of the C extension) that calculate and branch: no memory access and no calls yet. Loops are
unrolled round by round, so a proof needs a largest number of rounds, and not a big one. In code that
multiplies or divides (RV32IM) it finds differences, but it can hardly ever prove yet that there are none.
[The examples](examples/README.md) show what Matchmark settles today and what it does not. Of [120 pairs of
C functions](benchmarks/arithmetic/README.md) that a compiler turned into code without loops, it settles 116
within two minutes each.

For Armv6-M, Matchmark can give both answers for straight-line code that uses the modeled
arithmetic instructions and `bx lr`. Other Arm instructions are not covered yet.

Is your processor missing? [These steps](docs/adding-a-processor.md) lead to it, and an AI agent can do most of
the work.

## The three answers

| Answer | What it means | What you get |
|---|---|---|
| `equivalent` | For every input you said matters, both pieces of code return to the same place with the same results | A proof you can recheck without trusting Matchmark |
| `different` | There is an input on which they disagree | That input, and a proof that they disagree on it |
| `unknown` | Neither was proved | The reason |

`equivalent` is never a guess and never "all our tests passed". Lean's proof checker has to accept
a proof of the exact statement, or the answer is `unknown`.

## Install a release

**There is no release yet**, so the command below does not work before the
[first one](tasks/first-release.md) is made. Until then, [build it from the source](#try-it).

```sh
curl -sSfL https://raw.githubusercontent.com/Runitupshawty/matchmark/main/tools/install.sh | bash
```

[The script](tools/install.sh) is for x86-64 or Arm Linux and for macOS on Apple silicon. It puts the
`matchmark` command in `~/.local/bin` and installs the Lean version that the release was built with,
which takes about 3 GB. It uses [elan](https://github.com/leanprover/elan), the Lean version manager,
and installs that too if you do not have it. It does not change your shell settings, and it says so if
`~/.local/bin` is not on your `PATH`, the list of folders where your shell looks for commands. To remove
Matchmark, delete `~/.local/bin/matchmark` and `~/.local/lib/matchmark`.

A *checksum* is a short number computed from a file. The script installs nothing unless the download has
the checksum that the release lists. That catches a broken download, but not a release in which somebody
replaced both. A released program is also one that GitHub built: if you would rather not rely on that,
build it yourself.

The script's first lines say how to choose another folder or an older release. There is no Windows
installer yet; on Windows, build from source.

## Try it

To build from source, you need Linux, macOS or Windows and [elan](https://github.com/leanprover/elan),
the Lean version manager. It fetches the right Lean version by itself. On Windows, run the commands below
in Git Bash. The test suite also needs Python 3.

```sh
git clone https://github.com/Runitupshawty/matchmark
cd matchmark
lake build
```

[This question](examples/overflow-average/claim.json) is about the average of two unsigned numbers.
The left code adds them and halves the sum. The right code takes a detour that cannot overflow:

```console
$ .lake/build/bin/matchmark compare examples/overflow-average/claim.json
different
With a0 = 0x00000001, a1 = 0xffffffff, all other registers 0:
  a0 is 0x00000000 after the left code and 0x80000000 after the right code
Inputs: every input
Compared: the return address and all registers except t0-t6
Proof accepted by: Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
```

[This one](examples/average/claim.json) compares two different detours, and keeps the proof:

```console
$ .lake/build/bin/matchmark compare examples/average/claim.json --certificate out/average-proof
equivalent
Inputs: every input
Compared: the return address and all registers except t0-t6
Proof accepted by: Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
Certificate: out/average-proof
```

Anyone can check that proof again without trusting whoever made it, or the search that found it:

```sh
.lake/build/bin/matchmark recheck out/average-proof --claim examples/average/claim.json
```

For a pull request or the summary of a GitHub run, `--markdown` writes an answer of `compare` or `recheck`
as Markdown, with the instructions of both sides next to each other. Every instruction is in it, so long
code makes a long text, and GitHub limits how long a comment may be.

```sh
.lake/build/bin/matchmark compare examples/average/claim.json --markdown >> "$GITHUB_STEP_SUMMARY"
```

To make a claim from compiled RISC-V functions:

```sh
.lake/build/bin/matchmark claim old.o new.o --function NAME > claim.json
```

See [claim files](docs/claim-file.md#from-compiled-functions) for the calling convention and limits.

`.lake/build/bin/matchmark --help` lists everything else.

## Why

Rewriting old firmware, optimizing a routine or changing compilers always raises the same question:
does the new code still do exactly what the old code did? Testing can only try some inputs. A proof
covers all of them.

A *match mark* is the line a mechanic scribes across two parts before taking them apart, so that
they go back together exactly as they were.

## Read more

- [What Matchmark is for](docs/charter.md), what it promises and what it is not
- [How it works](docs/how-it-works.md), from the question to the checked answer
- [What you have to trust](docs/trusted-base.md), and what you do not
- [Claim files](docs/claim-file.md) and [certificates](docs/certificate.md)
- [Adding a processor](docs/adding-a-processor.md), from a page about it to the first answers
- [Roadmap](docs/roadmap.md) with risks and open questions, and the [decisions](docs/decisions/README.md) so far
- [Research](docs/research/README.md): similar tools, processor models, and Rattle

## Working on it

People and AI agents are both welcome. Start with [CONTRIBUTING.md](CONTRIBUTING.md), or go straight
to [AGENTS.md](AGENTS.md): it explains the task queue, the one check command and which files a
verdict rests on. If Matchmark ever gives you a wrong `equivalent`, please
[report it privately](SECURITY.md).

## Licence

[Apache License 2.0](LICENSE). Copyright 2026 The Matchmark Authors.
