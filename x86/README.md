# x86-64 starter package

A starting point for x86-64. It is a Lean package of its own that builds on an open-source model of x86 processors.
[`lakefile.toml`](lakefile.toml) names the model and its fixed commit. Lake downloads it; no code of it is copied here.

The `matchmark` command does not use this package, and no verdict rests on it. Matchmark itself depends on nothing but
Lean.

## Build

```sh
cd x86
lake build
```

The first build downloads the repository of the model (about 150 MB) and builds the model, which takes a few minutes. It works
with the Lean version of Matchmark. The model itself names Lean 4.33.1. With Lean 4.37.1 one of its own checks,
`X86.Proofs.Proved`, fails with "X86.Base.Trie replaces compiled code". This package does not import that check.
Instead, [`Examples.lean`](MatchmarkX86/Examples.lean) checks which axioms its proofs use.

On Windows, Git has to be allowed to make symbolic links, because the model contains some. Untested there.

## What there is

| File | Contents |
|---|---|
| [`Claim.lean`](MatchmarkX86/Claim.lean) | `decode`, what it means that code `Runs` to its end or `Returns` to its caller, and what `Equivalent` and `Different` mean |
| [`Memory.lean`](MatchmarkX86/Memory.lean) | What aligned loads and stores of 1, 2, 4 and 8 bytes do to memory |
| [`Jump.lean`](MatchmarkX86/Jump.lean) | What `jmp` and conditional jumps by a fixed distance do |
| [`Stack.lean`](MatchmarkX86/Stack.lean) | What `push`, `pop`, `call` by a fixed distance and `ret` do |
| [`Examples.lean`](MatchmarkX86/Examples.lean) | Nine claims with proofs |
| [`StackExamples.lean`](MatchmarkX86/StackExamples.lean) | Four claims about the stack with proofs |
| [`FunctionExamples.lean`](MatchmarkX86/FunctionExamples.lean) | Two claims about a whole function that GCC compiled, with proofs |

| Left | Right | Proved |
|---|---|---|
| `mov rax, rdi; add rax, rsi` | `mov rax, rsi; add rax, rdi` | equivalent, with all flags |
| `xor eax, eax` | `mov eax, 0` | equivalent, without flags |
| `xor eax, eax` | `mov eax, 0` | different, if the carry flag matters |
| `mov rax, [rdi]; mov [rdi], rax` | `mov rax, [rdi]` | equivalent, with all flags, if RDI is canonical and a multiple of 8 |
| `mov [rdi], rax` | nothing | different, because memory differs |
| `mov rax, rdi; cmp rdi, rsi; je end; mov rax, rsi; end:` | `cmp rdi, rsi; mov rax, rsi` | equivalent, with all flags, if the target of the jump is canonical |
| the same with `jne` | `cmp rdi, rsi; mov rax, rsi` | different |
| `again: sub rdi, 1; jne again` | `mov edi, 0` | equivalent, without flags, if the start of the code is canonical |
| the same loop | `mov edi, 1` | different |
| `push rdi; pop rax` | `mov rax, rdi` | equivalent, with all flags, but for the 8 bytes below RSP, if these are canonical and RSP is a multiple of 8 |
| `push rdi; pop rax` | `mov rax, rdi` | different, if the bytes below RSP matter |
| `call f; jmp end; f: mov rax, rdi; ret; end:` | `mov rax, rdi` | equivalent in the same way, if all targets are canonical too and the shadow stack is off |
| the same with `f: mov rax, rsi; ret` | `mov rax, rdi` | different |
| `long add(long a, long b) { return a + b; }` from GCC 13.3 with `-fcf-protection=none -O0`, nine instructions | the same with `-O2` in place of `-O0`: `lea rax, [rdi+rsi]; ret` | equivalent but for RDX, the flags and the 24 bytes below RSP, if `Called` holds |
| the same | `lea rax, [rdi+rsi+1]; ret` | different |

`Called` says that RSP is a multiple of 8, that the 24 bytes below it and the 8 bytes from it on have canonical addresses,
that the return address is canonical and outside the code, and that the shadow stack is off.

`Equivalent` holds for every processor of the model, and for all registers and all memory that meet `Usual` and what
the claim assumes. `Usual` is 64-bit mode without alignment checks, address tags or LASS, and without the two marks
that an instruction can leave for the next one (RF and the interrupt shadow). At the end all of memory has to agree,
but for the bytes that the claim names in `scratch`. Where the model leaves a result open, as with the auxiliary flag
after `xor`, it holds for every choice.

## Add a pair

1. Write the bytes of each instruction into a `Claim`.
2. Show what each instruction decodes to, with `by decide +kernel`. `#eval reprStr (decode [0x48, 0x01, 0xF0])` prints it.
3. If the code uses memory or the stack, set `assume` to say that each address fits (`Fits`). If it jumps, say there that
   each target is canonical (`Reachable`), as `room` does in the examples. For `call` and `ret`, `callCopy` is the example.
   Name in `scratch` the bytes below RSP that a push or call may change, as `below` does. If both sides are functions
   with a `ret` at the end, set `returns` and take `Called` as the example.
4. Go through both runs with `finishes_step`, one instruction at a time, as in the examples. Its number says how many
   bytes into the code the instruction starts. `ends_readMem` and `ends_writeMem` give the result of a load and of a
   store, `ends_push` and `ends_pop` that of a push and a pop, and `ends_jmp`, `ends_jcc`, `ends_call` and `ends_ret` that
   of a jump, a call and a return. `finishes_end` ends a side, and `finishes_ret` ends a function.
5. For a loop, go through one round and use induction on a number that gets smaller in each round, as
   `countDown_left` does.
6. Prove that the registers and memory agree.

## Limits

- A run has to end. It may go through a loop any number of times. `Equivalent` is false if an allowed input leads to a run
  that does not end, and no such input shows `Different`. What a jump passes over does not matter. A run does not end if
  it stays in a loop forever, or if it reaches
  - a jump that is taken, a call or a return that leads into the middle of an instruction or out of the
    code, unless it is the return of a function to its caller,
  - for a function (`returns`), the end of its code, or the return address while RSP is not 8 above its start, as after
    `ret 8`,
  - a fault, a locked instruction, or one that needs an optional processor feature, such as AVX,
  - bytes that mean different instructions on different processors, such as those of `lzcnt`,
  - a repeated string instruction, such as `rep movsb`, unless RCX is 0,
  - an instruction after the code has left 64-bit mode.
- The code is not part of memory. A result holds only if neither side stores to its own code or loads from it.
- Memory is simpler than in a real machine. Every address leads to the byte of the same number, so no two addresses share
  a byte. No page is missing or protected, and no other thread or device changes memory. Two sides that are equivalent
  here can still differ for another thread, or in which accesses fault.
- The lemmas in `Memory.lean` cover aligned accesses that do not go through FS or GS.
- The lemmas in `Stack.lean` cover pushes, pops, calls and returns of 8 bytes at an aligned RSP. `push` and `pop` have to
  name a register, `call` has to go by a fixed distance, and `ret` takes no number.
- `call` and `ret` need the shadow stack to be off (`shadowActive`). That is a second, protected stack on which a processor
  can keep return addresses to check them.
- What is called has to be part of the code of the claim. A function (`returns`) has to be called from outside its code.
- If a claim names bytes in `scratch`, as `pushPop` does with those below RSP, one side can replace the other only where
  no later code reads what these bytes held.
- A run leaves out traps, breakpoints and the check of branch targets.
- Both sides start at the same address. RIP is not compared at the end, because the two sides can have different lengths.
- Proofs are written by hand. There is no search, no claim file and no judge.
- The model is a research preview that is not maintained. Its authors say that its agreement with real processors is
  tested, not proved.

[Adding a processor](../docs/adding-a-processor.md) has the steps to full support. It asks for a model in
`Matchmark/Trusted/` that is written from the processor's manual. This model is something to compare that one with.
