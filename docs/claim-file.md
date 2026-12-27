# Claim files

A claim file is the question you ask Matchmark: two pieces of machine code, which inputs matter and
which results have to be the same. It is a JSON file.

```json
{
  "format": 1,
  "processor": "rv32i",
  "left": ["40155513", "00008067"],
  "right": ["00155513", "00008067"],
  "assume": [{"register": "a0", "below": "0x80000000"}],
  "mayDiffer": ["t0-t6"]
}
```

`matchmark show` says in words how a claim file is understood. Look at that before you rely on an
answer:

```console
$ .lake/build/bin/matchmark show examples/assumed-nonnegative/claim.json
Left:
  40155513  srai a0, a0, 1
  00008067  ret
Right:
  00155513  srli a0, a0, 1
  00008067  ret
Inputs: every input with a0 below 0x80000000 (unsigned)
Compared: the return address and all registers except t0-t6
```

## The keys

| Key | Needed | Meaning |
|---|---|---|
| `format` | yes | Always `1` |
| `processor` | yes | `"rv32i"` for 32-bit RISC-V, `"rv32ic"` if the code may have 16-bit instructions too, or `"armv6-m"` for Arm Cortex-M0 and M0+ |
| `left`, `right` | yes | The two pieces of code |
| `assume` | no | Conditions on the registers when the code is entered. Without them every input counts |
| `mayDiffer` | no | Registers whose final values are not compared. Without them all registers are compared |
| `compareFlags` | no | Arm only: whether final flags must match; defaults to `false` |

**Code** is either a list of instruction words, each written as eight hexadecimal digits the way
`objdump` prints them, or the path of a binary file, seen from the folder of the claim file. In a
binary file the lowest byte of each word comes first, as in memory. To get one from a compiled
object file:

```sh
riscv64-elf-objcopy -O binary -j .text code.o code.bin
```

**16-bit instructions** are part of nearly all RISC-V firmware. They belong to the C extension of the
processor, and only `"processor": "rv32ic"` accepts them. Each is written as four hexadecimal digits, again
the way `objdump` prints them, and may stand next to 32-bit ones:

```json
"processor": "rv32ic",
"left": ["952e", "8082"],
"right": ["00b50533", "00008067"]
```

The lowest two bits of an instruction say how long it is. An entry whose length does not fit them is an
error, and so is a binary file that ends in the middle of an instruction. A binary file is read from its
start, so there must be no data between the instructions. A branch into the middle of a 32-bit instruction
is not covered: code that gets there has no verdict.

For a difference, both sides must reach a `ret` for the same input within the search's step limit.
The search follows conditional branches and jumps as well as RV32I arithmetic and `lui`. A path
that leaves the code, does not return in time, or reaches an unsupported instruction gives no result
for that input.

`equivalent` is possible for code with branches, but not yet for code with loops: there the answer can be
`unknown` even when both sides always do the same. The same goes for code in which some branch leads out of
the code or to an unsupported instruction, even if no input takes it.

**Conditions** say what a register holds at the start. All of them have to hold at the same time.

| Condition | Meaning |
|---|---|
| `{"register": "a1", "equals": "7"}` | The register holds exactly this value |
| `{"register": "a0", "below": "0x80000000"}` | The register is below this value, as an unsigned number |

Numbers are strings, decimal or hexadecimal with `0x`, and at most 32 bits long.

**Registers** go by their usual names (`zero`, `ra`, `sp`, `a0`, `t0`, ...), by `fp`, or by number
(`x0` to `x31`). `mayDiffer` also takes ranges such as `a1-a7`.

## Armv6-M claims

Arm code is a list of four-digit hexadecimal halfwords, or a binary file with the low byte first.
A 32-bit instruction occupies two list entries; the current model does not cover such instructions.
Registers are `r0` through `r12`, `sp` (`r13`) and `lr` (`r14`). The program counter `pc` (`r15`)
is not a register in a claim. Ranges such as `r0-r3` are accepted in `mayDiffer`.

Whole-register `equals` and `below` conditions use strings as above. A bit condition uses a number
from 0 to 31 and a numeric 0 or 1, for example `{"register": "lr", "bit": 0, "equals": 1}`.
A flag condition uses `N`, `Z`, `C` or `V`, for example `{"flag": "C", "equals": 1}`.
`compareFlags` is a boolean; if omitted, flags may differ.

A return requires bit 0 of `lr` to be one. Put that condition in the claim yourself: Matchmark
never adds it. If even `lr` inputs count, the code cannot return for every permitted input and
there can be no `equivalent` verdict. The code is entered in Thumb state; see
[State and results](design/cortex-m.md#state-and-results) for exceptions that are not modeled.

For an ordinary Arm function, `"mayDiffer": ["r2", "r3", "r12", "lr"]` is a starting point;
include or exclude registers according to the function and its calling convention. The return
address is always compared separately. Flags normally do not count after a call. See the
[procedure call standard](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst).
For Arm claims `compare` finds and proves differences. It cannot prove yet that two pieces of Arm
code do the same, so the answer is `unknown` when it finds no difference.

## What to put under `mayDiffer`

The calling convention decides which registers a caller may still rely on after the call. In the
usual RISC-V convention these are not among them, so two versions of a function may leave different
values there:

```json
"mayDiffer": ["a1-a7", "t0-t6"]
```

Leave out `a1` if the function returns a 64-bit value, because its upper half is in `a1`. `ra` may
be listed too: the address that the code returns to is always compared by itself.

## Mistakes are errors

Matchmark never guesses what was meant. An unknown key, a key given twice, a number that does not
fit or a range that runs backwards is an error, and so is a file that is missing. If no input meets
the conditions, the answer is `unknown`: nothing can be said about code that is never run.

## From compiled functions

To extract a named function from two 32-bit, little-endian RISC-V ELF object files or linked
programs, write the command's output to a file:

```sh
matchmark claim old.o new.o --function example > claim.json
matchmark show claim.json
matchmark compare claim.json
```

If that does not work, the reason goes to standard error, and the output file stays empty.

The files need symbol tables with a unique, defined function of that name and a nonzero size.
The command rejects code that still needs relocation by the linker, including branch relocations.
Compile with `-mno-relax` or use a linked program to resolve them. It does not run a linker or
fetch code from other files. The generated claim accepts every register input and allows `a1-a7`
and `t0-t6` to differ, as for an ordinary ILP32 function returning one 32-bit value. For a 64-bit return, remove `a1` from `mayDiffer`; for a function returning nothing, you may
add `a0` to it. Edit the claim for a different calling convention or assumptions.
The command does not take files with 16-bit instructions yet. Compile with `-march=rv32i`, or
write the claim yourself with `objcopy` as above.
The code may contain instructions that Matchmark cannot yet prove anything about; those yield
`unknown` during comparison. Inspect the claim with `show` before relying on the answer.
