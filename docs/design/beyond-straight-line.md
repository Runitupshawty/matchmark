# Beyond straight-line code

Use a program counter and only forward, in-bounds branches first. Add byte-addressed memory next, with explicit permissions and observations. For loops, recommend unbounded agreement: both executions must be safe and must return together with matching observations, or both run forever. Never treat a fault, unsupported instruction, timeout, or exhausted search as divergence. These are proposals, not implemented features.

This design is **not ready to implement as a trusted change**: the required machine-code trials have not yet been completed. The generic verdict relation and its compatibility with today's runner compile; the processor extensions, their compatibility proof, and all three required machine-code examples still need trials. Do not use the examples below as if they were an accepted claim-file format.

## The meaning of a verdict

An input contains the initial registers and, once memory is supported, the initial memory. The two sides start from the same input. The claim selects allowed inputs and registers that may differ. It must have at least one allowed input. An observation contains the return target, every register not exempted by the claim, and, once memory is supported, the bytes the claim says to observe.

The following Lean relation compiles in the trial. It is the proposed common verdict layer; `returns` and `safe` must be defined from the real machine, not supplied by a proof search. The latter quantifies over **all finite prefixes** and excludes any reachable fault, including one after an arbitrarily long execution. A returned state is safe. The real deterministic machine must also prove that at most one observation is returned. These obligations prevent either an incomplete execution relation or an unsupported instruction from masquerading as an infinite run.

```lean
structure Semantics (I O : Type) where
  returns : I → O → Prop
  safe : I → Prop

def Equivalent {I O : Type} (l r : Semantics I O) (allows : I → Prop)
    (agree : O → O → Prop) : Prop :=
  (∃ i, allows i) ∧ ∀ i, allows i → l.safe i ∧ r.safe i ∧
    (∀ a, l.returns i a → ∃ b, r.returns i b ∧ agree a b) ∧
    (∀ b, r.returns i b → ∃ a, l.returns i a ∧ agree a b)

def Different {I O : Type} (l r : Semantics I O) (allows : I → Prop)
    (agree : O → O → Prop) : Prop :=
  ∃ i a b, allows i ∧ l.returns i a ∧ r.returns i b ∧ ¬ agree a b
```

`Different` here only covers two returned results that disagree; a termination mismatch has no `different` verdict yet. A proof of no return for one side would need its own explicit witness rule, and is not silently implied. `Different` requires two valid finite executions on an allowed input; faults cannot witness it. A failed proof is not a proof of the opposite verdict.

For today's runner, the following adapter and theorem compile using only the standard axioms. The proof is in the trial file. It proves compatibility **for the adapter**, not yet for a new program-counter runner.

```lean
def legacy (p : List Word) : Semantics Regs Exit where
  returns := fun r x => run p r = some x
  safe := fun r => ∃ x, run p r = some x

theorem old_iff_new (c : Claim) : c.Equivalent ↔
    Equivalent (legacy c.left) (legacy c.right) c.Allows c.Agree := by
  constructor
  · intro h
    refine ⟨h.someInput, ?_⟩
    intro r hr
    obtain ⟨a, b, ha, hb, hab⟩ := h.sameResult r hr
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, ?_⟩
    · intro a' ha'
      have : a' = a := Option.some.inj (ha'.symm.trans ha)
      subst a'
      exact ⟨b, hb, hab⟩
    · intro b' hb'
      have : b' = b := Option.some.inj (hb'.symm.trans hb)
      subst b'
      exact ⟨a, ha, hab⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro r hr
    obtain ⟨⟨a, ha⟩, _, hleft, _⟩ := h.2 r hr
    obtain ⟨b, hb, hab⟩ := hleft a ha
    exact ⟨a, b, ha, hb, hab⟩
```

Existing certificates continue to assert their original `Claim.Equivalent` statement. They cannot simply be reused for a newly named statement: the new judge must explicitly apply a checked compatibility theorem, after proving the new runner agrees with `run` on the old accepted programs. The adapter theorem alone does not establish that fact.

## Forward branches

A state gains a 32-bit byte-addressed program counter. Each side has its own aligned code base in the claim, and starts at that base. Code is an immutable list of 32-bit words. Require the code range and every sequential fetch to be aligned and non-wrapping. `pc + 4` and branch offsets follow RV32I arithmetic; reject cases where the required mathematical range wraps. The processor's link register effects must use the actual byte address, so code bases matter. A `ret` produces its masked register target as today's model does. It is the only accepted exit initially; a jump or fall-through out of the code is unsupported, not a return. A taken branch to an unaligned address is unsupported; an untaken branch does not fault merely because its target is unaligned. See the [RV32I instruction specification](https://github.com/riscv/riscv-isa-manual/blob/main/src/unpriv/rv32.adoc).

For this stage allow only conditional branches and direct jumps whose actual taken target is strictly later than the current instruction and inside the code. Reject indirect jumps other than `ret`. A validator can conservatively reject a backward target even when the branch is unreachable. Every non-return step then increases the instruction index, bounded by the number of words. Each run reaches a return or an unsupported state in at most that many steps; the latter gives `unknown`. This is not a claim that arbitrary RV32I code terminates.

The trusted processor layer needs concrete `State`, `step`, finite `reaches`, `returns` and `safe` definitions, with `step` explicitly distinguishing next, returned and unsupported. `returns` means a finite sequence of next steps followed by return; `safe` means no finite prefix reaches unsupported. In this forward-only stage the validator and bounded runner must prove that safe runs return. The relation above is the exact proposed verdict, but the exact Lean definitions of these new processor operations remain to be written and compiled. A solver may split on each branch condition and propose a proof for each feasible path. Lean checks the decoded words, each transition, path conditions and the final comparison.

Illustrative additions to the existing JSON claim format, with instruction words omitted for readability:

```json
{"format": 2, "processor": "rv32i", "left": "left.bin", "right": "right.bin",
 "leftBase": "0x00001000", "rightBase": "0x00002000",
 "assume": [], "mayDiffer": ["t0"]}
```

## Memory

Model ordinary data memory as `BitVec 32 → BitVec 8`. Words store the low byte at the lowest address; loads combine bytes in little-endian order and sign-extend signed loads. Permit only naturally aligned halfword and word accesses initially. An unaligned access, an access crossing the end of the 32-bit address space, or an access without permission is unsupported. Real platforms may handle unaligned accesses differently; this subset makes no claim about those cases. See the [RV32I load/store rules](https://docs.riscv.org/reference/isa/v20240411/_attachments/riscv-unprivileged.pdf).

Each region is a half-open mathematical interval `[base, base + length)`, with `base` read from the **initial** named register plus a signed constant. Resolve it once at entry. Reject underflow, overflow and ranges beyond `2^32`; zero length grants no bytes. Separate unions of readable and writable regions determine permissions. A load needs every byte readable; a store needs every byte writable. Regions may overlap: their permissions are the union and overlapping bytes are the same physical bytes, not separate buffers. Claims must explicitly assume disjointness when a proof needs it. `read` and `write` permissions do not imply one another.

Observe every byte in the union of writable regions at return, as well as the old registers and return target. This conservative default observes stack scratch too. A stack frame below the initial `sp` must be explicitly granted read/write permissions, for example `[sp - 64, sp)`; it is compared at return, so an implementation must restore its bytes unless the other leaves the same bytes. No implicit private stack, inaccessible memory, I/O devices, concurrency or volatile effects are modelled. Code bytes are immutable and writes to either code range are unsupported even if a data region includes them. The initial memory values are arbitrary and shared between the two runs. `sp` itself is compared unless explicitly exempted.

An invalid access on any allowed execution prevents `equivalent`, even if both sides make the same invalid access. An invalid execution cannot witness `different`; another allowed input with two valid, differing returns can. If search cannot establish the required facts, return `unknown`.

Illustrative format, not yet parsed:

```json
{"format": 2, "processor": "rv32i", "left": "left.bin", "right": "right.bin",
 "leftBase": "0x1000", "rightBase": "0x2000", "assume": [], "mayDiffer": ["t0"],
 "memory": {"read": [{"base": "a0", "offset": 0, "length": 8}],
            "write": [{"base": "sp", "offset": -64, "length": 64}]}}
```

The trusted step function must check every byte of an access, including immutable code, before updating memory. `safe`, `returns` and `Equivalent` remain the definitions above with full input and output states. The memory search can use read-after-write equations and split on whether addresses alias. Guessed disjointness must follow from the claim and be proved; treating distinct register names as distinct addresses is unsound. The kernel checks the generated equalities and every permission condition.

## Loops

There are three useful but different promises:

1. **Total correctness:** both return with the same observations for every allowed input. Strong and compatible with today's statement, but cannot certify two intentional infinite loops.
2. **Termination-sensitive agreement:** both are safe, both return together with equal observations or both run forever. Recommended for the general `equivalent` verdict. It says nothing about elapsed time or the number of steps.
3. **Bounded agreement:** compare behaviour only through a stated step bound. Useful for finding bugs but not an unbounded equivalence proof; expose it as a separate explicitly bounded result, never as `equivalent`.

For option 2 the common relation is the precise proposed statement. `safe` must mean absence of unsupported steps for *every* finite prefix. With a deterministic, progress-proved transition system, safe and no return means an infinite execution. Return matching is in both directions, so one side cannot return while the other runs forever. There are no observed I/O traces in this model; two diverging programs may perform different internal work. The model does not guarantee constant-time behaviour or equivalence under interaction with an environment.

A proof search can guess an invariant: a condition true initially and preserved by every loop iteration. The kernel checks initialization, preservation, exit agreement and, where required, a decreasing measure that proves termination. A relational invariant may relate states reached at different numbers of steps. Search limits, invalid accesses, unsupported operations, missing invariants, and an unproved progress or termination argument all mean `unknown`.

Illustrative loop claim adds no bound to `equivalent`:

```json
{"format": 2, "processor": "rv32i", "left": "loop-a.bin", "right": "loop-b.bin",
 "leftBase": "0x1000", "rightBase": "0x2000", "assume": [], "mayDiffer": ["t0"],
 "memory": {"read": [], "write": []}}
```

Open questions: the smallest deterministic step API and progress proof; the exact invariant interface and how to align loops with different iteration counts; how to prove safety for diverging paths; how to surface a proven termination mismatch; and how to keep proofs usable when the bounded search fails. The most informative next trial is two actual RV32I countdown loops, one incrementing once by two and the other twice by one, over every 32-bit input, with a hand-written invariant, full safety and return proof, and a second pair deliberately diverging. Check the generated theorem and axiom list; do not count a recursive arithmetic function as a machine-code loop.

## What the trial established

The standalone Lean file compiles with the pinned toolchain. `old_iff_new` reports `propext`, `Classical.choice`, and `Quot.sound`. A toy functional store commutation proof requires distinct addresses; a concrete different store and a countdown arithmetic invariant also compile, with no additional axioms. These toy functions are not RV32I code and do not validate byte order, word overlap, access checking, branch decoding, a real loop, or the judge. No absolute-value pair, real two-word store pair, memory `different` pair, or real loop pair has yet been proved. Those are required gates, not completed results.

## Other work

[LNSym](https://github.com/leanprover/LNSym) symbolically simulates Armv8 native code in Lean and keeps machine models, specifications and proofs separate. Take the separation of processor semantics from search and check generated proof terms in the kernel.

[s2n-bignum](https://github.com/awslabs/s2n-bignum) proves machine-code routines against mathematical specifications in HOL Light and describes assumptions linking the machine model to reality. Take the practice of stating preconditions and changed memory explicitly; Matchmark's relational statement is a different question.

[Alive2](https://github.com/AliveToolkit/alive2) validates LLVM transformations with a refinement relation and handles language-level undefined behaviour. Take the discipline of defining the exact direction and scope of a result; do not present bounded loop exploration as an unbounded machine-code equivalence proof.

[CompCert](https://compcert.org/man/manual.pdf) states compiler correctness in terms of observable behaviours and allows improvements over certain erroneous source behaviours. Take its explicit distinction among termination, divergence and going wrong; Matchmark's proposed relation is symmetric and treats unsupported operations as unknown instead of adopting CompCert's refinement rule.

## Ordered work: forward branches and memory

The drafts below are task-file bodies. Before adding them to the queue, adjust their dependencies to the branches that actually land and split any item that cannot be finished in one sitting. Each trusted change requires an independent reader.

### 1. Trial forward execution

```yaml
title: Prove forward branch semantics on an absolute-value pair
milestone: 1
order: 10
status: open
needs:
size: medium
touches: Trials/Forward.lean
check: lake env lean Trials/Forward.lean
```

#### Goal

Validate the [forward branch design](#forward-branches) outside the trusted tree.

#### Done when

- Actual encoded RV32I absolute-value programs, one branching and one branchless, are proved equivalent for every 32-bit input, including the minimum signed value.
- The proof exercises both paths, checks instruction decoding, and prints its axioms. Keep trial files outside the repository until the implementation task.

#### Notes

The path in `touches` is a proposed trial path, not a currently tracked file. This gate is not done.

### 2. Decode forward control flow

```yaml
title: Decode direct branches and jumps
milestone: 1
order: 20
status: open
needs: trial-forward
size: medium
touches: Matchmark/Trusted/RV32.lean, Tests/Decode.lean
check: tools/check.sh
```

#### Goal

Decode the subset in [forward branches](#forward-branches) using the ISA's encoded offsets.

#### Done when

- Branch and direct-jump decoding has tests for negative and positive offsets, malformed encodings and alignment; unsupported instructions remain unsupported.
- An independent reader reviews the trusted diff.

#### Notes

Decoding a backward target does not make it permitted by the forward-only validator.

### 3. Run forward code and preserve old meaning

```yaml
title: Add a checked program counter runner
milestone: 1
order: 30
status: open
needs: decode-forward
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/Claim.lean, Tests/Forward.lean
check: tools/check.sh
```

#### Goal

Implement the [forward runner](#forward-branches) and connect its result to the old verdict.

#### Done when

- Tests cover both branch outcomes, jump outside code, malformed fetch, non-return, backward edges, and link addresses.
- A kernel-checked theorem relates the runner to `run` on every previously accepted program, and the verdict to `Claim.Equivalent`.
- An independent reader reviews the trusted diff.

#### Notes

If the compatibility theorem is not small, make it a separate task before changing the judge.

### 4. Add forward claims and proofs

```yaml
title: Read forward claims and find path proofs
milestone: 1
order: 40
status: open
needs: forward-runner
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Trusted/Project.lean, Matchmark/Prove/Equivalent.lean, Tests/Forward.lean
check: tools/check.sh
```

#### Goal

Carry the [forward claim](#forward-branches) from input to the judge.

#### Done when

- Real branch and branchless absolute-value words produce a kernel-checked `equivalent`; a wrong candidate and an out-of-code jump never do.
- Claim parsing and generated statements preserve both code bases. Old claim format and proof statements remain meaningful.
- An independent reader reviews the trusted diff.

#### Notes

Split parser and proof search into separate tasks if the arriving branch makes this too large.

### 5. Trial word stores

```yaml
title: Prove disjoint word stores and a difference
milestone: 2
order: 10
status: open
needs: forward-proofs
size: medium
touches: Trials/Memory.lean
check: lake env lean Trials/Memory.lean
```

#### Goal

Validate the [memory rules](#memory) before adding them to the judge.

#### Done when

- Two encoded programs storing two 32-bit words in opposite orders are proved equivalent with explicit alignment, permissions, no wrap and non-overlap.
- A second encoded pair is proved `different` on a permitted input. Both proofs print their axioms.

#### Notes

The path is a proposed trial path outside the repository. This gate is not done.

### 6. Model permitted memory

```yaml
title: Model byte memory and checked accesses
milestone: 2
order: 20
status: open
needs: trial-memory
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/Claim.lean, Tests/Memory.lean
check: tools/check.sh
```

#### Goal

Implement [byte memory and permissions](#memory) in trusted semantics.

#### Done when

- Tests cover byte order, sign extension, alignment, wrap, every byte of an access, region overlap, stack, immutable code, and unchanged bytes outside stores.
- Attempts to prove equivalence using an invalid access fail; independently review trusted changes.

#### Notes

Separate instruction decoding if needed to keep this task one sitting.

### 7. End-to-end memory verdicts

```yaml
title: Read memory regions and prove memory verdicts
milestone: 2
order: 30
status: open
needs: checked-memory
size: medium
touches: Matchmark/Trusted/ClaimFile.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Trusted/Project.lean, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Different.lean, Tests/Memory.lean
check: tools/check.sh
```

#### Goal

Carry the [memory claim](#memory) to the judge and search for both kinds of verdict.

#### Done when

- Both word-store trials are judged from claim files; an overlapping case and an out-of-permission access cannot get a wrong verdict.
- Writable bytes, including the specified stack, are compared. Region parsing, serialization, and the judge's copied trusted files are tested.
- An independent reader reviews the trusted diff.

#### Notes

Split parsing, statement generation and proof search into separate tasks if needed; preserve the end-to-end tests as the final slice.
