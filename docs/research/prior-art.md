# Prior art for machine-code equivalence

Other projects prove or test that two programs behave alike. They use different models and rest on different
trusted parts. Some have kernel-checked proofs about machine code: s2n-bignum uses HOL Light to prove
equivalence of selected routines.

A *proof kernel* is the small part of a proof assistant that checks proofs. A *model* is a precise description
of the machine's behaviour. Even a checked proof says only what its statement and model say; its assumptions
about input bytes, initial state, observations, termination and memory must match the intended comparison.

## Related work

| Work | What its sources establish | How it differs from Matchmark |
|---|---|---|
| [s2n-bignum and relational Hoare logic](https://arxiv.org/abs/2505.14348v1) | HOL Light proofs relate selected machine-code routines, including optimized and reference versions. A relational specification describes how two runs' states correspond, with preconditions, outputs and the parts of state each routine may change. | The proofs are in HOL Light and cover selected routines. Matchmark takes two pieces of code from its user and searches for the proof itself. |
| [PATE](https://github.com/GaloisInc/pate/tree/284879d8bb3865e0f96e430995b944af2fbf21a0) | Compares original and patched binaries for PowerPC and ARM, and reports differences, with an alignment of the two programs. | The linked source does not show a Lean-checked proof of each result. |
| [Semantic program alignment](https://theory.stanford.edu/~aiken/publications/papers/pldi19.pdf) | Uses examples to propose alignments and checks proof obligations for x86-64 programs, including loops and vectorized code. The [artifact](https://github.com/bchurchill/pldi19-equivalence-checker/tree/2e7707be99c10828970f1d96c2bcbb058936cbdc) is separate from the paper. | It targets x86-64. The examples guide the proof search and are not a proof; the results rest on the paper's assumptions. |
| [Alive2](https://github.com/AliveToolkit/alive2/tree/f984ca4bc09abb1189ff8698ec86b2de6f90afab) | Checks transformations of LLVM's intermediate language, with bounded loop handling and a treatment of undefined behaviour. Its refinement check is directional. | An LLVM result is not a proof about arbitrary machine-code pairs. |
| [backend-tv](https://github.com/regehr/alive2/tree/117391dab63195181e40c4e8a66ee6cc66a3a471/backend_tv) | Compares a function in LLVM's intermediate language with the AArch64 or 64-bit RISC-V code that LLVM makes from it. It translates the machine code back into that language and asks Alive2. | It checks a compiler's output against its input. The answer rests on a solver. |
| [Counter](https://shubhanigupta.github.io/pubs/oopsla20.pdf) | Compares C functions in LLVM's intermediate language, before optimization, with optimized x86 code, also with loops. Inputs from the solver that refute a guess guide the search for places that belong together. | It compares C with x86 code. The answer rests on solvers. |
| [LNSym](https://github.com/leanprover/LNSym/tree/9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e) | Provides an Armv8 AArch64 model and symbolic simulation in Lean. Symbolic simulation computes with expressions representing many possible inputs. | It models AArch64, which Matchmark does not cover. |
| [Islaris](https://www.cl.cam.ac.uk/~jp622/islaris.pdf) | Uses Sail architecture descriptions, symbolic execution and a program logic to verify machine code. | It is not a Lean library. |
| [llreve](https://github.com/mattulbrich/llreve/tree/68cb958c1c02177fa0db1965a8afd879a97c2fc4) | Compares two versions of a C program after its translation into LLVM's intermediate language, with loops and recursion, also under a condition on the inputs. | It takes C code. Unless an option is set, it assumes that whole numbers do not overflow. The answer rests on solvers. |
| [CryptOpt](https://adam.chlipala.net/papers/CryptoptPLDI23/) | Describes a proved checker relating a functional representation to x86-64 assembly. | Its proof is about the checker. Matchmark has a proof checked for each `equivalent` or `different` answer. |
| [objdiff](https://github.com/encounter/objdiff/tree/9aeec9cbab1a056ade7dc1f1625aacc41b0f8511) | Shows where the functions and data of two object files differ, for projects that rebuild a program from its machine code. | It compares instructions, not what they do: two functions that do the same with other instructions are shown as different. |

The tools above do not all make the same claims or solve the same problem. A meaningful comparison states
which bytes were checked, what inputs and outputs matter, what the machine is allowed to do, and whether both
programs terminate.

## What Matchmark does

Matchmark compares two pieces of machine code that the user supplies, under a claim that states which inputs
count and what is compared. It is written in Lean 4, has models of parts of RV32I with the C and M extensions
and of Armv6-M, and is open source under Apache-2.0. It gives three answers: `equivalent`, `different` and
`unknown`. The first two come with a proof that Lean's kernel has checked. For `different`, the proof is about
one particular input. Unsupported instructions, timeouts, crashes and solver-only answers give `unknown`.
