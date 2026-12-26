# Rattle, AnTT and Matchmark

Research checked on 25 December 2026 against [Rattle commit 3237c1496](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Matchmark has chosen Lean 4 as its proof-checking base. Rattle is interesting as a possible later front end and source of an x86 model; its proof assistant AnTT may eventually provide a second check of translated statements. None of those uses is an established end-to-end Matchmark pipeline. An SMT or SAT solver's answer alone remains `unknown`.

A *kernel* checks the final steps of a proof. A *contract* states what a function assumes and promises. A checked contract is useful only if it describes the behaviour the user intended to compare.

## What the project provides

| Component | Evidence and limits |
|---|---|
| [Rattle](https://github.com/anthropics/rattle/blob/3237c1496/rattle/README.md) | A systems language and compiler that generates proof obligations for AnTT. Its verified backend connects its intermediate representation, a lower-level program form, to executable bytes under stated assumptions. |
| [AnTT](https://github.com/anthropics/rattle/blob/3237c1496/antt/README.md) | A proof assistant with fast and slow checking paths. An independently rechecked term still needs its statement and assumptions inspected. |
| [x86 model](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md) | Processor semantics in Lean and AnTT, including decoding and execution. The [coverage list](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/docs/COVERAGE.md) identifies limits. It does not cover RV32I or Armv6-M. |
| [Lean compiler example](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86-demo/README.md) | Proves a small compiler's output has a specified behaviour. It is not a general command for comparing two arbitrary binaries. |

The upstream [threat model](https://github.com/anthropics/rattle/blob/3237c1496/rattle/docs/THREAT_MODEL.md) makes the boundaries explicit. The source frontend and its lowering to the intermediate representation are trusted for source meaning. The machine and operating-system models are assumptions about execution; agreement with hardware is tested rather than proved. Resource exhaustion and the exact contract affect what progress is promised. The document also records cache and frontend hazards, so a successful build alone does not identify the intended theorem.

The authors report a Lean proof about the slow AnTT kernel, but say its proof and scripts are not published; its scope excludes surrounding infrastructure and has stated assumptions. The same [description](https://github.com/anthropics/rattle/blob/3237c1496/antt/docs/kernel/proved.md) identifies Linux as the slow kernel's platform. These are upstream claims, not a proof independently reviewed here.

## Translating Lean proofs

The [translation pipeline](https://github.com/anthropics/rattle/blob/3237c1496/antt/mathlib/DETAILS.md) translates Lean declarations and checks generated material in AnTT. Translation changes the representation of types and propositions and has its own assumptions; AnTT accepting a translated statement does not by itself prove that it expresses the original statement. The project's [trust notes](https://github.com/anthropics/rattle/blob/3237c1496/antt/mathlib/TRUST.md) describe these boundaries. A working general translation of Matchmark theorems, or a general AnTT-to-Lean proof exporter, was not established by this research.

A previous local trial on 25 December 2026 built the x86 Lean package at commit `3237c1496` with Lean 4.33.1 and four Lean threads. It reported 420 jobs and 124.2 seconds, including toolchain download; it did not build the process model, demo or runner, and did not check agreement with hardware. The result is a single trial, not a performance guarantee. The [package instructions](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md) describe its build and separate checker.

## Licence and platform

The [root licence](https://github.com/anthropics/rattle/blob/3237c1496/LICENSE) and [notices](https://github.com/anthropics/rattle/blob/3237c1496/NOTICE) must be read alongside component notices, including the [x86 notice](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/NOTICE) and [translated Mathlib notice](https://github.com/anthropics/rattle/blob/3237c1496/antt/mathlib/NOTICE.md), before copying or distributing code. Upstream's [build instructions](https://github.com/anthropics/rattle/blob/3237c1496/rattle/README.md) target x86-64 Linux; a successful build of a single Lean package elsewhere does not establish support for the complete toolchain.

## What would change the decision

Reassess Rattle or AnTT as more than a later option if independent reviewers can reproduce and inspect the slow-kernel proof and its assumptions; translate a pinned Matchmark theorem with a reviewed connection between the original and translated statements; and check an end-to-end example binding both binaries, their inputs, observations and termination conditions. The workflow also needs clean-cache checks, a checked difference witness, supported target platforms, and a representative comparison of maintenance and checking costs with the Lean path.
