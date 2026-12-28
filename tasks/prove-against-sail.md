---
title: Prove add and div equal to the official RISC-V model
milestone: 6
order: 35
status: open
needs:
size: medium
touches: sail, tools/sail-proof.sh, .github/workflows, docs/research, docs/model-check.md, docs/trusted-base.md, tasks
check: tools/sail-proof.sh
---

## Goal

[Tests](../docs/model-check.md) compare Matchmark's RISC-V model with the official one, the Sail model, on a sample of
inputs. A proof covers every input. The Sail model can be translated to Lean, so both models can stand in one theorem.
Prove this for `add` and `div`, and find out what the other instructions need.

## Done when

- A Lean package of its own in the folder `sail` proves for `add` and for `div`: whatever the three register numbers
  are and whatever the registers hold, both models leave the same values in all 32 registers. This includes `x0`,
  division by zero, and the smallest number divided by -1.
- The proofs use Lean's three standard axioms and no others, and a check fails if that changes.
- `tools/sail-proof.sh` makes the Lean files from a fixed version of the Sail model and builds the proofs. A workflow on
  GitHub runs it. Matchmark builds without this package, and none of the generated files are in the repository.
- `docs/research/sail-proof.md` says how to repeat it, how long it takes and which versions fit together. If a step
  cannot be done, the page says which one and why.
- `docs/model-check.md` and `docs/trusted-base.md` say which instructions are proved equal and which are only tested.
- New tasks cover the other calculations, the conditions of branches, and loads and stores, if the way works for them.

## Notes

The build of [sail-riscv][cmake] has the target `generated_lean_rv32d`. Its [workflow for 64 bits][workflow] shows the
steps with `generated_lean_rv64d`.

[riscv-lean][riscv-lean] proves such theorems for 64 bits, `rtype_add_eq` and `div_eq` among them, in two steps: from
the translation to functions without the state, and from these to short definitions. Its licence is Apache 2.0 with the
LLVM exception. s2n-bignum has [such proofs][s2n] in HOL Light for its RV32IM instructions. Jumps and branches agree
only under a condition on alignment, and `ecall` and `ebreak` differ.

riscv-lean uses Lean 4.32.2, and [the library][lean-sail] that translated files need uses 4.34.1. The package can have
another version of Lean than Matchmark if `Matchmark/Trusted/RV32.lean` compiles with it unchanged. `bv_decide` adds an
axiom of its own, so it cannot be used.

[cmake]: https://github.com/riscv/sail-riscv/blob/63268e3e764eba0fb5b2ae508a1ef15f25d35b33/model/CMakeLists.txt
[workflow]: https://github.com/riscv/sail-riscv/blob/63268e3e764eba0fb5b2ae508a1ef15f25d35b33/.github/workflows/compile-lean.yml
[riscv-lean]: https://github.com/opencompl/riscv-lean/blob/10895ccbbcf4de1a9429509f343eaf086c031d10/RISCV/SailToRV64.lean
[s2n]: https://github.com/awslabs/s2n-bignum/blob/8426974d94b1d64539658dffcba70ae8eca135f0/tools/sail/docs/CLAIMS.md
[lean-sail]: https://github.com/rems-project/lean-sail
