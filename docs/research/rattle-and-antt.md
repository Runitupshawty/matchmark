# Rattle, AnTT and Matchmark

[Rattle](https://github.com/anthropics/rattle) is a systems language and compiler, and AnTT is its proof
assistant. This page compares them with Matchmark and describes them as of
[Rattle commit 3237c1496](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56).

A *kernel* checks the final steps of a proof. A *contract* states what a function assumes and promises. A
checked contract is useful only if it describes the behaviour the user intended to compare.

## How they differ

| | Rattle | Matchmark |
|---|---|---|
| Question | Does a program do what its contract says? | Do two pieces of machine code do the same, under a stated claim? |
| Proof checking | AnTT | Lean 4's proof checkers |
| Processors | [x86-64 Linux only](https://github.com/anthropics/rattle/blob/3237c1496/rattle/README.md#limitations) | Parts of RV32I with the C and M extensions, and of Armv6-M |

Matchmark uses neither Rattle nor AnTT. It depends on nothing but Lean. An SMT or SAT solver's answer alone
gives `unknown`.

## What Rattle provides

| Component | Evidence and limits |
|---|---|
| [Rattle](https://github.com/anthropics/rattle/blob/3237c1496/rattle/README.md) | A systems language and compiler that generates proof obligations for AnTT. Its verified backend connects its intermediate representation, a lower-level program form, to executable bytes under stated assumptions. |
| [AnTT](https://github.com/anthropics/rattle/blob/3237c1496/antt/README.md) | A proof assistant with fast and slow checking paths. An independently rechecked term still needs its statement and assumptions inspected. |
| [x86 model](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md) | Processor semantics in Lean and AnTT, including decoding and execution. The [coverage list](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/docs/COVERAGE.md) identifies limits. It does not cover RV32I or Armv6-M. |
| [Lean compiler example](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86-demo/README.md) | Proves a small compiler's output has a specified behaviour. It is not a general command for comparing two arbitrary binaries. |

The upstream [threat model](https://github.com/anthropics/rattle/blob/3237c1496/rattle/docs/THREAT_MODEL.md)
makes the boundaries explicit. The source frontend and its lowering to the intermediate representation are
trusted for source meaning. The machine and operating-system models are assumptions about execution; agreement
with hardware is tested rather than proved. Resource exhaustion and the exact contract affect what progress is
promised. The document also records cache and frontend hazards, so a successful build alone does not identify
the intended theorem.

The authors report a Lean proof about the slow AnTT kernel, but say its proof and scripts are not published;
its scope excludes surrounding infrastructure and has stated assumptions. The same
[description](https://github.com/anthropics/rattle/blob/3237c1496/antt/docs/kernel/proved.md) identifies Linux
as the slow kernel's platform. These are upstream's own claims, and no Matchmark verdict rests on them.

## Translating Lean proofs

The [translation pipeline](https://github.com/anthropics/rattle/blob/3237c1496/antt/mathlib/DETAILS.md)
translates Lean declarations and checks generated material in AnTT. Translation changes the representation of
types and propositions and has its own assumptions; AnTT accepting a translated statement does not by itself
prove that it expresses the original statement. The project's
[trust notes](https://github.com/anthropics/rattle/blob/3237c1496/antt/mathlib/TRUST.md) describe these
boundaries. The pipeline works in one direction, from Lean to AnTT. Matchmark's theorems are not translated.

## Licence and platform

Copying or distributing Rattle's code is subject to the
[root licence](https://github.com/anthropics/rattle/blob/3237c1496/LICENSE), the
[notices](https://github.com/anthropics/rattle/blob/3237c1496/NOTICE) and the component notices, including the
[x86 notice](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/NOTICE) and the
[translated Mathlib notice](https://github.com/anthropics/rattle/blob/3237c1496/antt/mathlib/NOTICE.md).
Upstream's [build instructions](https://github.com/anthropics/rattle/blob/3237c1496/rattle/README.md) target
x86-64 Linux; a successful build of a single Lean package elsewhere does not establish support for the
complete toolchain. The
[package instructions](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md)
describe how to build the x86 model and its separate checker.
