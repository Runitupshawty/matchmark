# Processor models for machine-code equivalence

An *instruction-set architecture* (ISA) describes the instructions and machine state visible to software. A
*processor model* states those rules precisely enough to execute or reason about them. Tests can find
disagreements between models and hardware; passing tests does not prove they always agree.

Matchmark has models of parts of RV32I with the C and M extensions and of Armv6-M.
[Design](../design/README.md#processors) says how models are written,
[How the model is checked](../model-check.md) says what they are compared with, and the
[roadmap](../roadmap.md) has the order of further processors. Every verdict is conditional on the stated
bytes, machine model and environment.

## Sources by target

The coverage and licence of a source hold for the exact version named.

| Target | Source and established scope | Limits |
|---|---|---|
| RV32I | [RISC-V Sail model](https://github.com/riscv/sail-riscv/tree/63268e3e764eba0fb5b2ae508a1ef15f25d35b33) describes RV32 and RV64 configurations. Its [build definition](https://github.com/riscv/sail-riscv/blob/63268e3e764eba0fb5b2ae508a1ef15f25d35b33/model/CMakeLists.txt) includes Lean generation with RV32 targets. The model has a [BSD-2-Clause licence](https://github.com/riscv/sail-riscv/blob/63268e3e764eba0fb5b2ae508a1ef15f25d35b33/LICENCE). | A generated definition is not automatically proof of agreement with hardware. No proof connects Matchmark's model with it. |
| RV64 | [opencompl/riscv-lean](https://github.com/opencompl/riscv-lean/tree/10895ccbbcf4de1a9429509f343eaf086c031d10) describes executable and proof-oriented RV64 semantics and a connection to Sail. | It is not an RV32I model. |
| Armv6-M | [Arm's M-profile overview](https://www.arm.com/architecture/cpu/m-profile) identifies the architecture family, and the [architecture manual](https://developer.arm.com/documentation/ddi0419/latest) defines the instructions. [Ghidra's ARM language descriptions](https://github.com/NationalSecurityAgency/ghidra/tree/c5dfd33d93f7368e8a8b569c18a5d33af834e4f8/Ghidra/Processors/ARM/data/languages) are an auxiliary source for instruction decoding and translation. | No redistributable, proof-ready Lean 4 model of the M profile is available. Ghidra's descriptions are not by themselves a verified architecture specification. |
| AArch64 | [LNSym](https://github.com/leanprover/LNSym/tree/9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e) has an Armv8 model and proofs in Lean. [Sail Arm](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8) supplies separate A-profile models. | A-profile coverage does not establish M-profile behaviour. Reuse of Sail Arm is subject to its [licence](https://github.com/rems-project/sail-arm/blob/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a/LICENSE) and patent terms. |
| PowerPC VLE | [Ghidra's VLE description](https://github.com/NationalSecurityAgency/ghidra/blob/c5dfd33d93f7368e8a8b569c18a5d33af834e4f8/Ghidra/Processors/PowerPC/data/languages/ppc_vle.sinc) describes instruction decoding and translation. | Exact chip and exception coverage are not established. Standard PowerPC coverage does not establish VLE support. |
| TriCore | [Ghidra's TriCore descriptions](https://github.com/NationalSecurityAgency/ghidra/tree/c5dfd33d93f7368e8a8b569c18a5d33af834e4f8/Ghidra/Processors/tricore/data/languages) provide processor-specific language files. | A model based on them needs comparison with the exact target's manual and hardware. No proof-ready Lean model is available. |
| x86-64 | [Rattle's x86 model](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md) includes Lean and AnTT definitions. | Its [coverage document](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/docs/COVERAGE.md) states limitations, and reuse is subject to its licence. [`x86/`](../../x86/README.md) has first proofs on it, which no verdict rests on. |

Ghidra's [SLEIGH documentation](https://ghidra.re/ghidra_docs/languages/html/sleigh) describes a language for
instruction decoding and translation to p-code, an intermediate representation. This is useful evidence for a
decoder, but neither the descriptions nor their translation establish a proof of correspondence with a
processor. Reusing Ghidra's files is subject to its
[licence](https://github.com/NationalSecurityAgency/ghidra/blob/c5dfd33d93f7368e8a8b569c18a5d33af834e4f8/LICENSE)
and the notices of individual components.

## What an RV32I model can be compared with

- The Sail model, at a fixed version and configuration, instruction by instruction and on complete small
  programs.
- The independently implemented [Spike simulator](https://github.com/riscv-software-src/riscv-isa-sim).
- Hardware, where available.
- The [RISC-V architectural tests](https://github.com/riscv/riscv-arch-test). Tests whose expected results
  come from Sail are not independent evidence against Sail.
