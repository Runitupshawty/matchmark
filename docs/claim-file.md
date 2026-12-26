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
| `processor` | yes | Always `"rv32i"`, 32-bit RISC-V with the base instruction set |
| `left`, `right` | yes | The two pieces of code |
| `assume` | no | Conditions on the registers when the code is entered. Without them every input counts |
| `mayDiffer` | no | Registers whose final values are not compared. Without them all registers are compared |

**Code** is either a list of instruction words, each written as eight hexadecimal digits the way
`objdump` prints them, or the path of a binary file, seen from the folder of the claim file. In a
binary file the lowest byte of each word comes first, as in memory. To get one from a compiled
object file:

```sh
riscv64-elf-objcopy -O binary -j .text code.o code.bin
```

For a difference, both sides must reach a `ret` for the same input within the search's step limit.
The search follows conditional branches and jumps as well as RV32I arithmetic and `lui`. A path
that leaves the code, does not return in time, or reaches an unsupported instruction gives no result
for that input. Proving equivalence with branches is not yet supported, so the answer can be
`unknown` even when the code is equivalent.

**Conditions** say what a register holds at the start. All of them have to hold at the same time.

| Condition | Meaning |
|---|---|
| `{"register": "a1", "equals": "7"}` | The register holds exactly this value |
| `{"register": "a0", "below": "0x80000000"}` | The register is below this value, as an unsigned number |

Numbers are strings, decimal or hexadecimal with `0x`, and at most 32 bits long.

**Registers** go by their usual names (`zero`, `ra`, `sp`, `a0`, `t0`, ...), by `fp`, or by number
(`x0` to `x31`). `mayDiffer` also takes ranges such as `a1-a7`.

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

The files need symbol tables with a unique, defined function of that name and a nonzero size.
The command rejects code that still needs relocation by the linker, including branch relocations.
Compile with `-mno-relax` or use a linked program to resolve them. It does not run a linker or
fetch code from other files. The generated claim accepts every register input and allows `a1-a7`
and `t0-t6` to differ, as for an ordinary ILP32 function returning one 32-bit value. For a 64-bit return, remove `a1` from `mayDiffer`; for a function returning nothing, you may
add `a0` to it. Edit the claim for a different calling convention or assumptions.
The code may contain instructions that Matchmark cannot yet prove anything about; those yield
`unknown` during comparison. Inspect the claim with `show` before relying on the answer.
