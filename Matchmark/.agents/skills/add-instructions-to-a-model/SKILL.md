---
name: add-instructions-to-a-model
description: Use when you add an instruction or a group to a processor model, including decode, step, objdump and QEMU comparisons.
---

# Add instructions to a model

## 1. Establish the meaning

- Read the official manual and link to it; do not copy its text. Start with the [RISC-V manual](https://docs.riscv.org/reference/isa/unpriv/rv32.html) or the [Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest).
- Before code, write down the traps relevant to the group: division by zero and signed overflow; signed and unsigned upper products; shifts by 32 or more; carry meaning no borrow; destination also used as input; `x0`; and flags that stay as they are.

## 2. Map the work

| Place | RISC-V | Arm |
|---|---|---|
| Decode, state and step | [RV32.lean](../../../Trusted/RV32.lean) | [Armv6M.lean](../../../Trusted/Armv6M.lean) |
| Processor name and claim | [ClaimFile.lean](../../../Trusted/ClaimFile.lean) | [ClaimFile.lean](../../../Trusted/ClaimFile.lean) |
| Answer text | [Show.lean](../../../Show.lean) | [Show.lean](../../../Show.lean) |
| Objdump and execution records | [model_check.py](../../../../tools/model_check.py): `decode.txt`, `execute.txt`, `execute-sail.txt`, `branches.txt`, `memory.txt`; [ModelCheck.lean](../../../../Tests/ModelCheck.lean) | [arm_decode_check.py](../../../../tools/arm_decode_check.py): `arm-decode.txt`; [ArmDecode.lean](../../../../Tests/ArmDecode.lean). [arm_model_check.py](../../../../tools/arm_model_check.py): `arm-execute.txt`, `arm-load.txt`, `arm-branch.txt`, `arm-bx.txt`, `arm-return.txt`; [ArmModelCheck.lean](../../../../Tests/ArmModelCheck.lean) |
| Proof clauses | [Operations.lean](../../../Prove/Sat/Operations.lean), [Step.lean](../../../Prove/Sat/Step.lean) | [Arm.lean](../../../Prove/Sat/Arm.lean) |
| Reason for `unknown` | [Plan.lean](../../../Prove/Sat/Plan.lean) | [ArmDifferent.lean](../../../Prove/ArmDifferent.lean), [ArmEquivalent.lean](../../../Prove/ArmEquivalent.lean) |
| Mistakes, documents and example | [plant_mistakes.py](../../../../tools/plant_mistakes.py), [trusted base](../../../../docs/trusted-base.md), [model checks](../../../../docs/model-check.md), [how it works](../../../../docs/how-it-works.md), [claim file](../../../../docs/claim-file.md), [examples](../../../../examples/) | Same |

Records named above live in [Tests/data](../../../../Tests/data/).
Check document case counts against the new records.

## 3. Extend the model

- Keep trusted files free of new imports and proofs; definitions evaluated by the kernel must be structurally recursive. [audit.lean](../../../../tools/audit.lean) rejects `partial` and other forbidden constructs.
- Refuse every encoding the model does not cover.
- Extend the record generator, the record reader and its expected count together. For Arm decoding, add the mnemonic and its numeric kind in `arm_decode_check.py`, then that kind in `Tests/ArmDecode.lean`. For execution, add cases in `arm_model_check.py`, the runs with extreme numbers in its `extreme_cases`, and update `Tests/ArmModelCheck.lean`, whose `inputs` says what each instruction reads.

## 4. Compare with independent tools

- Compare all combinations of relevant instruction fields, one-bit neighbours and random words with objdump.
- Compare corner values against each other, random values and register aliases with QEMU; use Sail for RISC-V where available.
- Run the `record` and `verify` modes described in [model checks](../../../../docs/model-check.md).
- Inspect `git diff` of the records: old lines must not change, and new lines must be additions.
- Run the relevant model test groups. Use `python3 tools/plant_mistakes.py --only "<name>"` for planted mistakes.

## 5. Check search and the verdict

- Without clauses, search may still find `different`, or prove `equivalent` when no input reaches the instruction or all its values are fixed.
- Say which of these cases the group can handle, and test each.
- Run claims of each instruction kind through `matchmark compare` and read the reason, including code ending without `ret`.
- Follow [read-trusted-code](../read-trusted-code/SKILL.md) for the independent reading.

## If an old test used the new instruction as unsupported

Search its word in `Tests/` and `examples/`, especially Input, Plan, Different, NoVerdict, Paths and Cli.
Replace it with one that remains uncovered; for RISC-V, `ecall` is `00000073`.
Check that the test does not pass for a different reason.

## If a handwritten proof stops compiling

Show every part required by `Agree`: the return target, registers and memory.

## If `unknown` gives the wrong reason

Reasons depend on instruction kind. Run a claim for each kind, including code without `ret`, and check the words it prints.
