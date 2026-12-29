---
title: Add a condition for small signed numbers in registers
milestone: 5
order: 65
status: done
needs: conditions-about-addresses
size: medium
touches: Matchmark/Trusted, Matchmark/Show.lean, Matchmark/Prove, Tests, tools/plant_mistakes.py, examples, docs/claim-file.md, tasks
check: tools/check.sh
---

## Goal

A C function with an argument of the type `signed char` or `short` gets a whole register, and
[the calling convention](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-cc.adoc) says that the
register holds the number with its sign. A claim cannot say this. So two versions of `x > 9`, one of which extends the
sign once more, are `different` with `a0 = 0x00000080`, a value that no caller passes: -128 arrives as `0xffffff80`.

## Done when

- Format 2 has the condition `{"register": "a0", "signed": 8}`: the register, read as a signed number, is from -128 to
  127. With `16` it is from -32768 to 32767. Any other number is an error that names the two.
- The two versions of `x > 9` are `equivalent` with the condition and `different` without it. An example has the first.
- Both searches use the condition, also together with other conditions on the same register.
- `matchmark show` says `a0 from -128 to 127 (signed)`, and the condition stands in the statement that the judge gets.
- `docs/claim-file.md` describes the condition and says under
  [compiled functions](../docs/claim-file.md#from-compiled-functions) when to add it.
- A new task covers the same condition for Arm claims.

## Notes

`multipleOf` shows all places that a condition needs: `Cond` and `Cond.Holds` in `Matchmark/Trusted/Claim.lean`, the
reader and the writer in `ClaimFile.lean`, `Challenge.lean`, `Matchmark/Show.lean`, and in `Matchmark/Prove` the files
`Memory.lean`, `Input.lean`, `Different.lean` and `Sat/Check.lean`. The trusted ones need an independent reading.

`tools/plant_mistakes.py` changes lines of `Claim.lean`, `ClaimFile.lean` and `Challenge.lean` by their exact text,
among them the reader's match on the keys. `tools/check.sh` does not try these mistakes, so run the script, and plant
mistakes for the new condition in it.

In the clauses, "from -128 to 127" says that bits 7 to 31 are the same bit.

For `unsigned char` and `unsigned short`, `below` with 256 or 65536 says the same. The compiler checker backend-tv
[builds this rule into its checks][backend-tv]. Matchmark does not add the condition by itself, because the machine code
does not show the type of an argument.

[backend-tv]: https://github.com/regehr/alive2/blob/117391dab63195181e40c4e8a66ee6cc66a3a471/backend_tv/riscv2llvm.cpp#L102-L175
