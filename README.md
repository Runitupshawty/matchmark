<p align="center">
  <img src="docs/images/logo.svg" width="112" alt="">
</p>

<h1 align="center">Matchmark</h1>

<p align="center">
  Proves that two pieces of machine code do the same, or shows an input where they differ.
</p>

<p align="center">
  <a href="https://github.com/Runitupshawty/matchmark/actions/workflows/check.yml"><img src="https://github.com/Runitupshawty/matchmark/actions/workflows/check.yml/badge.svg?branch=main" alt="check"></a>
  <a href="https://lean-lang.org"><img src="https://img.shields.io/badge/proofs-Lean_4-blue" alt="proofs in Lean 4"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/licence-Apache_2.0-blue" alt="Apache License 2.0"></a>
</p>

<p align="center">
  <a href="#install">Install</a> ·
  <a href="#quick-start">Quick start</a> ·
  <a href="#what-it-covers">What it covers</a> ·
  <a href="#documentation">Documentation</a> ·
  <a href="docs/roadmap.md">Roadmap</a> ·
  <a href="CONTRIBUTING.md">Contributing</a>
</p>

Matchmark compares two versions of a function in machine code, such as the one before and the one after a rewrite, an
optimization or a compiler update. Tests try some inputs. Matchmark proves that both versions do the same for every
input, or shows one where they differ. If it can do neither, it says so. [Lean](https://lean-lang.org), a language for
writing and checking proofs, checks every proof.

| Answer | What it means | What you get |
|---|---|---|
| `equivalent` | For every input that counts, both versions return to the same place with the same results | A proof that anyone can check again |
| `different` | There is an input for which both versions return and their results differ | That input, and a proof that they differ on it |
| `unknown` | Neither of the two is proved | The reason |

## Example

Both of these RISC-V functions calculate the average of two unsigned numbers:

| Left | Right |
|---|---|
| `add  a0, a0, a1` | `and  t0, a0, a1` |
| `srli a0, a0, 1` | `xor  a0, a0, a1` |
| `ret` | `srli a0, a0, 1` |
| | `add  a0, a0, t0` |
| | `ret` |

The sum on the left can need more than 32 bits, and then its highest bit is lost. Matchmark finds two numbers for which
that happens:

```console
$ matchmark compare examples/overflow-average/claim.json
different
With a0 = 0x00000001, a1 = 0xffffffff, all other registers 0:
  a0 is 0x00000000 after the left code and 0x80000000 after the right code
Inputs: every input
Compared: the return address and all registers except t0-t6
Proof accepted by: Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
```

[Another example](examples/average/) compares the right function with a third one that never loses a bit either. The
answer is `equivalent`. To run the examples, clone this repository: the install script does not bring them.

## Install

On Linux (x86-64 or Arm) and on macOS (Apple silicon):

```sh
curl -sSfL https://raw.githubusercontent.com/Runitupshawty/matchmark/main/tools/install.sh | bash
```

[The script](tools/install.sh) puts the `matchmark` command in `~/.local/bin`. It also installs the version of Lean that
the release was built with, which takes about 3 GB, and [elan](https://github.com/leanprover/elan), the Lean version
manager, if you do not have it. Shell settings stay as they are, and the script says so if `~/.local/bin` is not on your
`PATH`, the list of folders where your shell looks for commands. The first lines of the script say how to choose another
folder or another release.

Nothing is installed unless the download has the *checksum* that the release lists, a short number computed from the
file. That catches a broken download, but not a release in which somebody replaced both the file and its checksum. The
programs of a release are built by GitHub.

To remove Matchmark, delete `~/.local/bin/matchmark` and `~/.local/lib/matchmark`.

### Build it from the source

This works on Linux, macOS and Windows, and needs Git and [elan](https://github.com/leanprover/elan), which fetches the
right version of Lean by itself. On Windows, use Git Bash. The test suite also needs Python 3.

```sh
git clone https://github.com/Runitupshawty/matchmark
cd matchmark
lake build
.lake/build/bin/matchmark --help
```

Type `.lake/build/bin/matchmark` where the commands below say `matchmark`.

## Quick start

Take a function out of two compiled files (ELF) for 32-bit RISC-V, and compare the two versions. For Arm code, [write
the claim file by hand](docs/claim-file.md#armv6-m-claims).

```sh
matchmark claim old.o new.o --function NAME > claim.json
matchmark show claim.json
matchmark compare claim.json --certificate proof
```

- `claim` writes a [claim file](docs/claim-file.md): both pieces of code, which inputs count and which results have to
  be the same. [Compiled functions](docs/claim-file.md#from-compiled-functions) says which files it reads.
- `builds` lists functions and data in two compiled programs, and can answer for changed functions.
- `show` says in words how the claim is understood.
- `compare` gives the answer. With `--certificate` it keeps the proof in a folder.

Somebody else can check that proof with a claim file of their own, without trusting whoever made it or the search that
found it:

```sh
matchmark recheck proof --claim claim.json
```

With `--markdown`, `compare` and `recheck` write an answer for a pull request or for the summary of a GitHub run, with
the instructions of both versions next to each other. Long code makes a long text, and GitHub limits how long a comment
may be.

```sh
matchmark compare claim.json --markdown >> "$GITHUB_STEP_SUMMARY"
```

To check the claims of a project on every pull request, [add a step to its workflow](docs/github-check.md):

```yaml
- uses: Runitupshawty/matchmark@main
  with:
    claims: |
      claims/parse.json
```

The [examples](examples/README.md) have claims to try, among them bugs from [a C library](examples/digit-range/) and
from [a compiler](examples/wrong-optimization/). `matchmark --help` lists all options.

## What it covers

| | RISC-V, 32 bits (RV32I) | Arm Cortex-M0 and M0+ (Armv6-M) |
|---|---|---|
| Calculations | All but `auipc` | The ones marked `covered` in [this table](docs/design/cortex-m.md#first-instructions) |
| 16-bit instructions | Those of the [C extension](docs/claim-file.md#16-bit-instructions) that stand for a covered 32-bit one | All that are covered have 16 bits |
| Multiplication and division | Differences, and proofs where both sides [multiply or divide the same numbers](docs/claim-file.md#processors-that-multiply-and-divide), or multiply by a constant | Not covered |
| Branches and loops | Up to 4,096 steps for each input, and [two loops that go round together](docs/how-it-works.md#loops-in-step) any number of times | Matchmark finds differences, with up to 4,096 steps for each input, but does not prove that there are none |
| Jumps to an address in a register | Only `ret` | Only returns with `bx`; proofs only with `bx lr` |
| Memory | In the [parts of it that the claim names](docs/claim-file.md#memory): differences with every load and store, proofs where each address is a register's first value plus a constant, as in a stack frame, an array of fixed length or a copy from one buffer to another, is in a [table of up to 256 numbers](docs/how-it-works.md#tables), or moves with [two loops that go round together](docs/how-it-works.md#loops-in-step) | Not covered |
| Calls | `jal` to functions that the [claim describes](docs/design/calls.md): differences, with what each call answers, and [proofs](docs/design/calls.md#how-a-proof-goes) | Not covered |
| Interrupts, system instructions, floating point | Not covered | Not covered |

An input that gets to something that is not covered rules out `equivalent`, and the answer names the reason.

A benchmark has [120 pairs of C functions](benchmarks/arithmetic/README.md) that a compiler turned into RV32I code
without loops. Matchmark settles 116 of them within two minutes each.

[Adding a processor](docs/adding-a-processor.md) has the steps for one that is missing.

## How it works

1. **The search** looks for an input that shows a difference, and for a proof that there is none. It uses test runs and
   a *SAT solver*, a program that searches for a solution to a huge puzzle of true and false. What it finds is only a
   proposal.
2. **The judge** writes the exact statement down in Lean, from the claim and a model of the processor, and compares it
   with the one that the proposed proof is about.
3. **The proof checkers** that come with Lean all go through the proof. If one of them refuses it, the answer is `unknown`.

A mistake in the search can cost an answer, but it cannot make one wrong. What an answer does rest on is
[small enough to read](docs/trusted-base.md).

## Documentation

| | |
|---|---|
| **Use it** | [Claim files](docs/claim-file.md), [checks on GitHub](docs/github-check.md), [certificates](docs/certificate.md), [examples](examples/README.md) |
| **Know what an answer is worth** | [What Matchmark is for](docs/charter.md), [what you have to trust](docs/trusted-base.md), [how the processor models are checked](docs/model-check.md) |
| **Understand it** | [How it works](docs/how-it-works.md), [design](docs/design/README.md), [research](docs/research/README.md) on similar tools and processor models |
| **Extend it** | [Adding a processor](docs/adding-a-processor.md), [contributing](CONTRIBUTING.md), [working in the code](AGENTS.md) |

## Roadmap

The goal is any function, of any program, for any processor. [The roadmap](docs/roadmap.md) leads there in nine
[milestones](https://github.com/Runitupshawty/matchmark/milestones?state=all), and each open task is an
[issue](https://github.com/Runitupshawty/matchmark/issues) under its milestone.

## Contributing

People and AI agents are welcome. [CONTRIBUTING.md](CONTRIBUTING.md) says what helps most and how to take a task. The ones
under [good first issues](https://github.com/Runitupshawty/matchmark/contribute) need no Lean.

If Matchmark ever gives a wrong `equivalent` or `different`, please [report it privately](SECURITY.md).

## The name

A *match mark* is the line that a mechanic scribes across two parts before taking them apart, so that they go back
together exactly as they were.

## Licence

[Apache License 2.0](LICENSE). Copyright 2026 The Matchmark Authors.
