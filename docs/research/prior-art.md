# Prior art for machine-code equivalence

Research checked on 25 December 2026. Kernel-checked machine-code equivalence already exists: s2n-bignum uses HOL Light to prove equivalence of selected routines. Other tools compare binaries or prove compiler transformations with different models and trust boundaries. Matchmark's chosen base is Lean 4, beginning with straight-line RV32I arithmetic and then Armv6-M. A solver's answer alone leaves Matchmark's verdict `unknown`.

A *proof kernel* is the small part of a proof assistant that checks proofs. A *model* is a precise description of the machine's behaviour. Even a checked proof says only what its statement and model say; its assumptions about input bytes, initial state, observations, termination and memory must match the intended comparison.

## Related work

| Work | What its sources establish | What to take from it |
|---|---|---|
| [s2n-bignum and relational Hoare logic](https://arxiv.org/abs/2505.14348v1) | HOL Light proofs relate selected machine-code routines, including optimized and reference versions. A relational specification describes how two runs' states correspond. | Study preconditions, outputs and the parts of state each routine may change. This is prior kernel-checked machine-code equivalence. |
| [PATE](https://github.com/GaloisInc/pate/tree/284879d8bb3865e0f96e430995b944af2fbf21a0) | Compares original and patched binaries for PowerPC and ARM, and reports differences. | Study its alignment and reports; a Lean-checked proof of each result is not established by this source. |
| [Semantic program alignment](https://theory.stanford.edu/~aiken/publications/papers/pldi19.pdf) | Uses examples to propose alignments and checks proof obligations for x86-64 programs, including loops and vectorized code. | Treat examples as a way to guide proof search, not as a proof. Check the paper's assumptions and the [artifact](https://github.com/bchurchill/pldi19-equivalence-checker/tree/2e7707be99c10828970f1d96c2bcbb058936cbdc) separately. |
| [Alive2](https://github.com/AliveToolkit/alive2/tree/f984ca4bc09abb1189ff8698ec86b2de6f90afab) | Checks transformations of LLVM's intermediate language, with bounded loop handling. Its refinement check is directional. | Its negative examples and treatment of undefined behaviour are useful, but an LLVM result is not a proof about arbitrary machine-code pairs. |
| [LNSym](https://github.com/leanprover/LNSym/tree/9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e) | Provides an Armv8 AArch64 model and symbolic simulation in Lean. Symbolic simulation computes with expressions representing many possible inputs. | Study its proofs and implementation. It is AArch64, not the chosen initial RV32I or Armv6-M target. |
| [Islaris](https://www.cl.cam.ac.uk/~jp622/islaris.pdf) | Uses Sail architecture descriptions, symbolic execution and a program logic to verify machine code. | Study its treatment of machine state and model boundaries; it is not a Lean library. |
| [CryptOpt](https://adam.chlipala.net/papers/CryptoptPLDI23/) | Describes a proved checker relating a functional representation to x86-64 assembly. | Distinguish a proof that a checker is correct from a separately checked proof artifact for each run. |

The earlier draft suggested LNSym as the first implementation substrate. The project has since chosen RV32I first and Armv6-M next; LNSym remains a useful source of Lean proof techniques.

## Scope of the search

On 25 December 2026 we searched GitHub repositories and the papers and project documentation linked above for binary equivalence, proof-producing checkers and Lean processor models. We did not find an open Apache-2.0 tool combining user-supplied machine-code pairs, explicit input and output relations, three verdicts, and a Lean-kernel-checked proof for each conclusive result. This is a limited search, not evidence that no such tool exists. The cited tools do not all make the same claims or solve the same problem.

A meaningful comparison must state which bytes were checked, what inputs and outputs matter, what the machine is allowed to do, and whether both programs terminate. A `different` result also needs a checked proof for its particular input. Unsupported instructions, timeouts, crashes and solver-only answers remain `unknown` under Matchmark's rules.
