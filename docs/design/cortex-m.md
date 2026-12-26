# Armv6-M: a small, checkable first model

Start with the five arithmetic encodings below and the final `bx lr`. Keep a separate Arm claim and statement next to the existing RV32 claim. This repeats a little code, but keeps both statements short enough to audit and leaves existing RV32 proofs alone. Compare the return target and all registers except the explicitly listed caller-saved registers; ignore flags at return by default. Allow a claim to opt into comparing flags. Return `unknown` for every instruction, state or control-flow case outside the model.

This is a plan, not an implemented processor or a proof about physical hardware. The initial scope is deliberately smaller than Armv6-M: no memory, interrupts, faults, branches other than the final return, instruction timing, or self-modifying code. State the precondition that execution is uninterrupted in Thumb state and each instruction fetch succeeds. A kernel proof establishes a fact about the model, not a correspondence theorem with a chip.

## First encodings

A halfword is one 16-bit instruction value, written most significant bit first. `d`, `n`, and `m` are three-bit register numbers, so they name r0–r7. `i` is an unsigned immediate. `NZ` means update N and Z and preserve C and V; `NZCV` means update all four. The exact first version is:

| Bits 15…0 | Instruction and effect | Flags |
|---|---|---|
| `0001100mmmnnnddd` | `adds Rd,Rn,Rm`: add registers | NZCV |
| `0001101mmmnnnddd` | `subs Rd,Rn,Rm`: subtract Rm from Rn | NZCV |
| `00100dddiiiiiiii` | `movs Rd,#imm8`: set Rd to the zero-extended constant | NZ |
| `0100000000mmmddd` | `ands Rdn,Rm`: bitwise AND | NZ |
| `0100000011mmmddd` | `lsrs Rdn,Rm`: logical shift right by the low eight bits of Rm | NZC; V preserved |
| `0100011101110000` | `bx lr`: finish and return | unchanged |

These are the chosen first encodings, not all the arithmetic instructions in Armv6-M. Immediate shifts, `adcs`, `sbcs`, high-register arithmetic, other `bx` operands, all 32-bit instructions, and every other halfword are not covered. The decoder must reject all architectural UNPREDICTABLE encodings even if a disassembler assigns them a name. Reject truncated code, an early `bx lr`, a missing final `bx lr`, and trailing halfwords. Never treat a failed decode as a no-op. Later tasks can extend this table only with manual references and boundary tests.

## State and results

Use 32-bit r0–r14 and four booleans N, Z, C and V. r13 is SP, r14 is LR; model PC as control flow, not an ordinary input register. The included arithmetic reads and writes only r0–r7. The return uses the final LR: require bit 0 to be one, clear it to obtain the even return address, and otherwise return `none` (not a verdict). The target and final state are the result. Model all entry flag combinations, even though the procedure call standard does not promise their values. No input constraint may silently select a flag value.

[AAPCS32, sections 6.1.1 and 6.1.2](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst) permits r0–r3 and r12 to be used as scratch, and leaves NZCV undefined across a public interface; r0 and sometimes r1 carry results depending on the return type. A callee preserves r4–r8, r10, r11 and SP; r9 is platform-specific, and LR need not be preserved. For the default claim, compare r0, r1, r4–r11, SP and the return target; permit r2, r3, r12 and LR to differ, and do not compare flags. This is conservative about r9 and r1, and is not a claim that an arbitrary function follows the ABI. For a different return type or private interface, explicitly change the compared set. Comparing two functions' preserved registers does not itself prove either preserves the incoming values; a separate preservation condition is needed for ABI conformance. There is no memory result in this slice.

## Claim file

The existing parser is under construction. Proposed JSON, with halfwords in execution order, independent of byte order in an object file:

```json
{
  "processor": "armv6-m",
  "left": ["4008", "4770"],
  "right": ["4008", "4008", "4770"],
  "assume": [{"register": "r0", "below": "0x80000000"},
             {"flag": "C", "equals": true},
             {"register": "lr", "bit": 0, "equals": true}],
  "mayDiffer": ["r2", "r3", "r12", "lr"],
  "compareFlags": false
}
```

The sample compares `ands r0,r1` once with twice. Require exactly four hexadecimal digits per halfword. A flag condition is either N, Z, C or V and a Boolean; register conditions are exact equality, unsigned less-than, or a named bit equal to a Boolean. The LR condition makes the modeled return valid for every allowed input. All assumptions apply to the *same* initial state on both sides. Missing `mayDiffer` and `compareFlags` select the defaults above; render them explicitly before judging. Resolve the compatibility policy for an omitted `processor` on existing RV32 files in the parser task: accept it only as the historical RV32 meaning and render it explicitly. Reject unknown keys, conflicting conditions, invalid registers and malformed widths. Impossible conditions cannot establish equivalence. Check byte order explicitly if a later loader accepts binaries.

## Trusted boundary and statements

Two options: (1) define a processor record containing instruction, state, exit and run types and parameterize every claim, serializer and proof statement; (2) keep RV32 unchanged and put a parallel, concrete Arm statement next to it. Choose (2) for this first extension. The former reduces repeated logic but puts dependent types and an extra layer of dispatch in every verdict a reader must follow, and risks changing existing theorem statements. A later refactor can prove both instances of one general statement after both are stable.

Add `Matchmark/Trusted/Armv6M.lean` for decode, step and run, and `Matchmark/Trusted/ArmClaim.lean` for the following shape. `ClaimFile` and `Challenge` must dispatch on an explicit processor and serialize every condition and comparison choice. `Project.files` must embed the exact Arm trusted sources and imports used by the judge. The CLI and proof search may select or construct proofs but cannot decide a verdict. Keep the current RV32 source text, imports and theorem meanings intact. Add wrong-processor, dropped-condition, changed-flags, return-address and unsupported-word negative tests to the judge. A second reader must review every trusted change.

The following standalone Lean definitions compiled with the pinned Lean version. `run` is a parameter here to make the statement independently checkable; production binds it to the concrete trusted Arm runner. `Flags → Bool` makes this sketch concise; production should use a four-constructor flag name so a claim can be serialized and checked for equality. `Reg = Fin 15` excludes PC; code must also enforce the return rule described above.

```lean
import Lean
namespace Design
abbrev Word := BitVec 32
abbrev Half := BitVec 16
abbrev Reg := Fin 15
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
structure State where
  regs : Reg → Word
  flags : Flags
structure Exit where
  target : Word
  state : State
inductive Cond
  | eq (r : Reg) (v : Word)
  | below (r : Reg) (v : Word)
  | flag (which : Flags → Bool) (value : Bool)
  | bit (r : Reg) (index : Fin 32) (value : Bool)
def Cond.Holds (s : State) : Cond → Prop
  | .eq r v => s.regs r = v
  | .below r v => (s.regs r).toNat < v.toNat
  | .flag f v => f s.flags = v
  | .bit r i v => (s.regs r).getLsbD i.val = v
structure Claim where
  left : List Half
  right : List Half
  assume : List Cond
  mayDiffer : List Reg
  compareFlags : Bool

def Claim.Allows (c : Claim) (s : State) : Prop :=
  ∀ p ∈ c.assume, p.Holds s

def Claim.Agree (c : Claim) (a b : Exit) : Prop :=
  a.target = b.target ∧
  (∀ r, r ∉ c.mayDiffer → a.state.regs r = b.state.regs r) ∧
  (c.compareFlags = true → a.state.flags = b.state.flags)

def Claim.Equivalent (run : List Half → State → Option Exit) (c : Claim) : Prop :=
  (∃ s, c.Allows s) ∧ ∀ s, c.Allows s →
    ∃ a b, run c.left s = some a ∧ run c.right s = some b ∧ c.Agree a b

def Claim.Different (run : List Half → State → Option Exit) (c : Claim) : Prop :=
  ∃ s a b, c.Allows s ∧ run c.left s = some a ∧ run c.right s = some b ∧ ¬ c.Agree a b
end Design
```

`Equivalent` requires at least one allowed input, both successful runs, and agreement for every allowed input. `Different` requires a concrete allowed input, two successful runs, and disagreement. Neither assertion may follow from a crash or unsupported instruction. A proof must be checked against the exact generated statement by `lake comparator`, with only the three project-approved axioms.

## Behaviour sources and second opinions

The authority for this slice is [Armv6-M Architecture Reference Manual](https://developer.arm.com/documentation/ddi0419/latest), DDI 0419, with section numbers from issue C: A2.3 for registers and status, A2.2 for arithmetic and A4.4 for instruction behavior, A5.1–A5.2 for instruction encoding and invalid space, and chapter A6.7 for each instruction's encoding and operation. In particular use the named entries ADD (register) A6.7.3, SUB (register) A6.7.66, AND (register) A6.7.7, LSR (register) A6.7.38, MOV (immediate) A6.7.39, and BX A6.7.15. Read the manual's individual instruction restrictions as well as the table. Do not copy its text or pseudocode into the implementation. The [AAPCS32](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst) specifies the public-interface rules; it does not define every private interface.

Use GNU Arm `objdump` as an independently developed decoding comparison, QEMU system emulation as an execution comparison, and optionally [Ghidra's Arm SLEIGH descriptions](https://github.com/NationalSecurityAgency/ghidra/tree/master/Ghidra/Processors/ARM/data/languages) and actual Cortex-M0 hardware as further opinions. None is an authority for an unpredictable encoding, and agreement among tools is testing, not a proof of correspondence.

## Comparison plan

Exhaustively enumerate all 65,536 halfwords through the decoder and GNU `arm-none-eabi-objdump -D -b binary -marm -Mforce-thumb`, normalizing aliases and instruction widths. Disassemble each candidate in isolation with enough padding to identify 32-bit prefixes, so one candidate cannot consume the next. For each covered word compare operands and operation, not only the mnemonic. For every other word assert that the model returns `none`. Objdump may decode a prefix as part of a 32-bit instruction and may accept architecturally invalid encodings; cross-check those against the manual rather than treating its output as an oracle. Pin versions, byte order, seed and recorded expectations; commit fixtures so `lake test` does not require QEMU.

For behavior, use `qemu-system-arm -M microbit -nographic -semihosting` with a bare-metal Cortex-M0 ELF, a reset vector, and a small semihosting reporter. This system-mode route works on macOS and Linux without Linux Arm user emulation. The harness must install initial registers and NZCV immediately before the instruction, capture them immediately afterward, and report all modeled registers and flags; its own setup must not overwrite the observation. Compare at least 200 cases per covered operation plus all 16 incoming NZCV combinations and chosen edges: zero, one, all ones, signed extrema, carry and overflow boundaries, equal registers, and destination/source aliasing. For register shifts include counts 0, 1, 31, 32, 33, 255 and 256. Also test actual `bx lr` with odd and even LR in a fault-aware separate harness. Cross-check fixed expectations against the manual, then regenerate fixtures deterministically. Test both success and refusal, including code with early returns and unsupported words. QEMU's response to invalid or unpredictable cases is not expected behavior.

## Traps to keep visible

- Register shifts use the low eight bits of the count, not the low five as RV32 does. A zero count preserves C; 32 and values above 32 have distinct rules. For the immediate LSR and ASR encodings, an encoded zero means a shift of 32; they are outside the first slice. LSL immediate zero is a separate alias case.
- Subtraction's C means **no borrow**. Overflow is signed overflow, not unsigned carry. ADC uses the incoming C; SBC subtracts the inverse of incoming C. Both are excluded until modeled and tested.
- AND and MOV update N and Z but preserve C and V. A comparison instruction may update flags without writing a register. Inputs to later instructions include the flags a previous instruction wrote.
- Low-register field widths and high-register forms are not interchangeable. SP, PC and special combinations can have restrictions or different meanings. Check every case against the manual before expanding coverage.
- `bx lr` requires the low bit set for Thumb state; the effective target clears it. Returning `none` for an even LR is deliberate and must apply to both verdicts. A condition limiting LR can make this precondition explicit, but the judge must not silently add it to the user's claim.

## Trial results and limits

A standalone Lean 4.37.1 sketch implements `adds`, `subs`, `ands`, register `lsrs` and a final `bx lr`, including NZCV and the low-bit return rule. The theorem `and_twice` proves, for every sketch state, that `ands; ands; bx` and `ands; bx` have equal modeled results. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. It does not establish that either program returns for every input, and the sketch is not a decoder or a production claim.

A separate bare-metal trial ran on QEMU 11.2.0's `microbit` Cortex-M0, assembled with Apple clang 21.0.0 and linked with GNU binutils 2.47.20260726. A fixed seed produced 400 cases: 100 each for register ADD, SUB, AND and LSR, including selected extrema, shift boundaries, and all incoming NZCV patterns. QEMU's captured r0, r1 and NZCV matched the executable Lean sketch in all 400 cases. The harness emits through semihosting; on this QEMU the output appeared on standard error. It did not compare every register, exercise decoding or run `bx lr` as the return under test. The immediate MOV encoding and real chips were not tested. These results are samples, not a proof of the model.

## Ordered work

Each block is a task-file draft. Dependencies name the preceding blocks; add them to the actual queue only after the existing RV32 integration work lands. Every trusted change needs an independent reader and a review record in its pull request.

### 1. `arm-state`

```yaml
---
title: Define Arm state and return
milestone: 2
order: 10
status: open
needs:
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Tests/ArmState.lean, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Define registers, flags and final bx lr, including refusal on even LR. See this design.

#### Done when

- Unit tests cover odd and even LR, flag preservation and target masking.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 2. `arm-decode`

```yaml
---
title: Decode the first Arm halfwords
milestone: 2
order: 20
status: open
needs: arm-state
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Tests/ArmDecode.lean, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Decode the six table entries and reject other halfwords. See this design.

#### Done when

- Tests cover operands, all six forms, unrelated instructions and incomplete or early return.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 3. `arm-exec`

```yaml
---
title: Execute the first Arm halfwords
milestone: 2
order: 30
status: open
needs: arm-decode
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Tests/ArmExec.lean, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Add the five arithmetic operations and straight-line runner. See this design.

#### Done when

- Tests cover NZCV, shift counts 0, 32, 33 and 256, aliases, and failed runs.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 4. `arm-claim`

```yaml
---
title: State Arm verdicts
milestone: 2
order: 40
status: open
needs: arm-exec
size: medium
touches: Matchmark/Trusted/ArmClaim.lean, Tests/ArmClaim.lean, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Bind the concrete runner to explicit assumptions and comparisons. See this design.

#### Done when

- Tests reject vacuous equivalence, failure as difference, and altered flags or targets; review the statement independently.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 5. `arm-claim-file`

```yaml
---
title: Read and render Arm claims
milestone: 2
order: 50
status: open
needs: arm-claim
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Tests/ClaimFile.lean
check: tools/check.sh
---
```

#### Goal

Add explicit processor dispatch, halfwords, flags and bit conditions. See this design.

#### Done when

- Round trips preserve every field; malformed widths, unknown keys, wrong processor and lost conditions are rejected; old RV32 files remain compatible.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 6. `arm-judge`

```yaml
---
title: Judge Arm proof statements
milestone: 2
order: 60
status: open
needs: arm-claim-file
size: medium
touches: Matchmark/Trusted/Challenge.lean, Matchmark/Trusted/Project.lean, Tests/Project.lean
check: tools/check.sh
---
```

#### Goal

Embed the Arm trusted files and write the exact Arm statement into the judged project. See this design.

#### Done when

- Valid proofs are accepted; a proof of the wrong processor, flags, target or assumption is rejected; RV32 tests still pass.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 7. `arm-conformance`

```yaml
---
title: Compare Arm with independent tools
milestone: 2
order: 70
status: open
needs: arm-exec
size: medium
touches: tools/arm_model_check.py, Tests/ArmModelCheck.lean, Tests/data/arm-decode.txt, Tests/data/arm-execute.txt, Tests/data/arm-versions.txt, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Record exhaustive halfword decoding and deterministic QEMU cases as described above. See this design.

#### Done when

- All 65,536 words are checked and at least 200 runs per operation match; test fixtures work without external tools.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 8. `arm-proof`

```yaml
---
title: Prove a small Arm equivalence
milestone: 2
order: 80
status: open
needs: arm-judge, arm-conformance
size: medium
touches: Matchmark/Prove/ArmEquivalent.lean, Tests/ArmEquivalent.lean, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Build a proof for the AND-once versus AND-twice claim through the real judging path. See this design.

#### Done when

- The CLI or actual proof entry point returns equivalent with a kernel-checked proof; a changed compared result never gets equivalent.

#### Notes

Run the named check and record the independent trusted-code review when applicable.

### 9. `arm-cli`

```yaml
---
title: Run Arm claims from the command line
milestone: 2
order: 90
status: open
needs: arm-proof
size: medium
touches: Main.lean, Matchmark/Prove/ArmEquivalent.lean, Tests/ArmCli.lean, Tests/Main.lean
check: tools/check.sh
---
```

#### Goal

Connect the Arm claim, proof search and judge to the command-line entry point in this design.

#### Done when

- The example claim returns a judged equivalent proof from the command line; unsupported code, invalid returns and unproved differences return unknown. RV32 command-line behavior remains covered.

#### Notes

A different-verdict search is a later task; no difference may be asserted without a judged proof.

## Outlook: Armv7-M

Armv7-M adds broader Thumb-2 instruction coverage and processor features. Keep it a separately named processor with its own cited encoding and behavior scope; do not infer that an Armv6-M decoding rule covers every Armv7-M encoding. Reuse a proven statement interface only once both concrete models and their boundary tests justify it. Memory, exceptions and concurrency need separate designs.
