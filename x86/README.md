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
| [`Claim.lean`](MatchmarkX86/Claim.lean) | `decode` and `run` for a list of instructions, and what `Equivalent` and `Different` mean |
| [`Examples.lean`](MatchmarkX86/Examples.lean) | Three claims with proofs |

| Left | Right | Proved |
|---|---|---|
| `mov rax, rdi; add rax, rsi` | `mov rax, rsi; add rax, rdi` | equivalent, with all flags |
| `xor eax, eax` | `mov eax, 0` | equivalent, without flags |
| `xor eax, eax` | `mov eax, 0` | different, if the carry flag matters |

`Equivalent` holds for every processor of the model and for all registers in 64-bit mode. Where the model leaves a
result open, as with the auxiliary flag after `xor`, it holds for every choice.

## Add a pair

1. Write the bytes of each instruction into a `Claim`.
2. Show what each instruction decodes to, with `by decide +kernel`. `#eval reprStr (decode [0x48, 0x01, 0xF0])` prints it.
3. Unfold both runs with `simp only`, as in the examples, and prove that the registers agree.

## Limits

- Not covered: memory, jumps, calls, faults, and instructions that need an optional processor feature, such as AVX. Such
  code makes both `Equivalent` and `Different` false.
- `run` leaves out traps, breakpoints and the check of branch targets.
- RIP is not compared, because the two sides can have different lengths.
- Proofs are written by hand. There is no search, no claim file and no judge.
- The model is a research preview that is not maintained. Its authors say that its agreement with real processors is
  tested, not proved.

[Adding a processor](../docs/adding-a-processor.md) has the steps to full support. It asks for a model in
`Matchmark/Trusted/` that is written from the processor's manual. This model is something to compare that one with.
