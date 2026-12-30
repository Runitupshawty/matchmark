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
$ matchmark show examples/assumed-nonnegative/claim.json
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
| `format` | yes | `1`, `2` for RISC-V memory and for the [conditions](#the-keys) that need it, or `3` for [claims with calls](#claims-with-calls), which have [other keys](#claims-with-calls) |
| `processor` | yes | `"rv32i"` for 32-bit RISC-V. `"rv32im"` if it can also [multiply and divide](#processors-that-multiply-and-divide), `"rv32ic"` if the code may have [16-bit instructions](#16-bit-instructions) too, `"rv32imc"` for both. `"armv6-m"` for Arm Cortex-M0 and M0+ |
| `left`, `right` | yes | The two pieces of code |
| `memory` | no | Format 2: named parts of memory the code may use, and the [numbers](#given-numbers) that some of them hold |
| `assume` | no | Conditions on the input when the code is entered. Without them every input counts |
| `mayDiffer` | no | Registers whose final values are not compared. Without them all registers are compared |
| `compareFlags` | no | Arm only: whether final flags must match; defaults to `false` |

**Code** is either a list of instruction words, each written as eight hexadecimal digits the way the
disassembler `objdump` prints them, or the path of a binary file, seen from the folder of the claim file. In a
binary file the lowest byte of each word comes first, as in memory. To get one from a compiled object file:

```sh
riscv64-elf-objcopy -O binary -j .text code.o code.bin
```

**Conditions** say which inputs count, by what the registers hold at the start. All of them have to hold
at the same time.

| Condition | Meaning |
|---|---|
| `{"register": "a1", "equals": "7"}` | The register holds exactly this value |
| `{"register": "a0", "below": "0x80000000"}` | The register is below this value, as an unsigned number |
| `{"register": "a0", "multipleOf": 4}` | Format 2: the register is a multiple of this power of two |
| `{"apart": ["text", "sum"]}` | Format 2: the named parts share no byte |
| `{"register": "a0", "signed": 8}` | Format 2: the register, read as a signed number, fits in 8 bits (-128 to 127), or in 16 bits (-32768 to 32767) with `16` |

The numbers after `equals` and `below` are strings, decimal or hexadecimal with `0x`, and at most 32 bits
long. `signed` takes the number 8 or 16, without quotes. It says that the upper bits of the register are copies
of the sign bit of the byte or halfword in it, as after a sign extension.

**Registers** go by their usual names (`zero`, `ra`, `sp`, `a0`, `t0`, ...), by `fp`, or by number
(`x0` to `x31`). `mayDiffer` also takes ranges such as `a1-a7`.

### 16-bit instructions

The 16-bit instructions of RISC-V belong to the
[C extension](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html) of the processor. Only
`"processor": "rv32ic"` and `"rv32imc"` accept them. Each is written as four hexadecimal digits, again the
way `objdump` prints them, and may stand next to 32-bit ones:

```json
"processor": "rv32ic",
"left": ["952e", "8082"],
"right": ["00b50533", "00008067"]
```

The lowest two bits of an instruction say how long it is. With these two names, an entry whose length does
not fit them is an error, and so is a binary file that ends in the middle of an instruction. With `"rv32i"`
and `"rv32im"` every entry has eight digits, and one whose lowest two bits do not fit is an instruction that
the model does not cover. A binary file is read from its start, so there must be no data between the
instructions. A branch into the middle of a 32-bit instruction is not covered: code that gets there has no
verdict.

### Processors that multiply and divide

`mul`, `mulh`, `mulhsu`, `mulhu`, `div`, `divu`, `rem` and `remu` belong to the
[M extension](https://docs.riscv.org/reference/isa/unpriv/m-st-ext.html) of RISC-V, which not every
processor has. With `"processor": "rv32im"` or `"rv32imc"` the code may use them. With `"rv32i"` or
`"rv32ic"` the answer is `unknown` as soon as one of them is anywhere in the code, even where no input gets
to it.

Matchmark finds and proves differences in code with these instructions. It does not prove that a
multiplication or division gives the same on both sides, not even for identical code
([planned](../tasks/prove-products.md)). So when it finds no difference, the answer is `unknown`, unless no
input gets to such an instruction or both of its numbers are the same in every run.

## Code with branches and loops

For a difference, both sides must reach a `ret` for the same input within the search's step limit.
The search follows conditional branches and jumps as well as RV32I arithmetic and `lui`. A path
that leaves the code, does not return in time, or reaches an unsupported instruction gives no result
for that input.

`equivalent` is possible for code with branches, and for loops that end after a limited number of rounds
for every input. For a loop with very many rounds, or with a number of rounds that nothing limits, the answer
is `unknown` even when both sides always do the same ([planned](design/beyond-straight-line.md#loops-without-a-known-limit): loops
without a limit). A condition such as `below` can give the limit.
[How it works](how-it-works.md#loops) says how far a loop is followed. An unsupported instruction does no
harm as long as no input gets there. The same goes for a branch that leads out of the code: `equivalent` is possible
if no input takes it that way. If one does, the answer is `unknown` and names the input and the instruction.

## Memory

Format 2 is for RISC-V. Each part has a unique nonempty `name`, one register in `at`, `bytes`
from 1 through 4294967296, and `access` of `read`, `write` or `scratch`. `offset` is optional and
defaults to zero. It can be a whole JSON number from -2147483648 through 4294967295, or a decimal
or hexadecimal string like other condition values. The address is computed using the register at
entry and wraps around at 2^32. `multipleOf` takes a whole JSON number that is a power of two from 1
through 2147483648. `apart` names two distinct parts.

```json
{
  "format": 2, "processor": "rv32i",
  "left": ["00008067"], "right": ["00008067"],
  "memory": [
    {"name": "text", "at": "a0", "bytes": 64, "access": "read"},
    {"name": "sum", "at": "a1", "bytes": 4, "access": "write"},
    {"name": "stack", "at": "sp", "offset": -32, "bytes": 32, "access": "scratch"}
  ],
  "assume": [{"register": "a0", "multipleOf": 4}, {"apart": ["text", "sum"]}],
  "mayDiffer": ["t0-t6"]
}
```

`matchmark show` describes the code followed by:

```text
Inputs: every input with a0 a multiple of 4 and no byte in both the 64 bytes from a0 and the 4 bytes from a1
Memory: the code may use these parts, with the registers as they are at the start:
  64 bytes from a0: read
  4 bytes from a1: read and write
  32 bytes from sp - 32: read and write, not compared
Compared: the return address, all registers except t0-t6, and every byte of memory that is not only in parts marked "not compared"
This is plain memory: no devices, no other threads and no interrupts, and the code does not change itself.
```

`equivalent` is possible for loads and stores of every size at two kinds of addresses. One is a register's first value
plus a constant, as in a stack frame or in a loop through an array of fixed length. The other one depends on the input,
as in [`table[x & 15]`](../examples/table-lookup/), and is in one part of memory, which has at most 256 numbers of the
size that is loaded or stored. The claim has to say what the code relies on:

- `memory` has a part around all bytes that the code uses, and those that it stores to are in a `write` or
  `scratch` part.
- `assume` has `multipleOf` for the register, with 4 or a larger number if the code uses words (`lw`, `sw`), and
  with 2 for halfwords (`lh`, `lhu`, `sh`). An access at an address that is not a multiple of its size has no
  verdict. Code that uses only bytes needs no such condition.
- `assume` has a [`below`](#the-keys) condition for an index, if the code itself does not keep it inside the table.
- `assume` has an `apart` condition for each part that the code stores to and each other part that it uses,
  unless the two are at the same register. For two buffers and a stack, these are three conditions.

The examples [`clear-ten-words`](../examples/clear-ten-words/),
[`copy-four-words`](../examples/copy-four-words/) and
[`reverse-four-words`](../examples/reverse-four-words/) have such claims, for one buffer, for two, and for
two with a stack. In [`word-from-bytes`](../examples/word-from-bytes/) one side loads a word and the other its
four bytes. In [`store-then-load`](../examples/store-then-load/) two indexes have a condition. If Matchmark cannot
follow an address and finds no difference, the answer is `unknown`, and the reason names the instruction. The judge, the part of Matchmark that has a proof checked, can check a proof about any load or store that is
supplied separately.

`different` is possible for loads and stores of every size, at every address that the claim allows. The answer
names the bytes of memory that are not zero when the code is entered, and all registers and bytes that differ at
the end. This is the one for [`sum-nine-of-ten`](../examples/sum-nine-of-ten/), where one side leaves out the last
word:

```text
With a0 = 0x00001000, all other registers 0, memory at 0x00001024 = 01 00 00 00, all other memory 0:
  a0 is 0x00000001 after the left code and 0x00000000 after the right code
```

Without an `apart` condition two parts may overlap, and Matchmark tries inputs for which they do. A copy that is
only right for [two separate places](../examples/copy-four-words/) is [`different`](../examples/copy-overlapping/)
if the claim does not say that they are separate.

`multipleOf` also counts for code that uses no memory: `andi a0, a0, 3` and `li a0, 0` are
[`equivalent`](../examples/multiple-of-four/) if `a0` is a multiple of 4. A proof uses `apart` only for
loads and stores, and for the conditions of [called functions](#claims-with-calls). If code compares two addresses, and the results are the same just because the parts there
are apart, the answer is `unknown`, and the reason names the condition.

### Given numbers

A part can say which numbers it holds when the code is entered, with the key `holds`. Then only inputs with these
numbers count. `holds` is a list of words, written as strings like the values of conditions, such as `"0xedb88320"`,
or `{"file": "table.bin"}`, a binary file whose bytes are those of the part. The file is found from the folder of
the claim file, as the files of code are. A word is stored with its lowest byte first. The numbers have to fill the
part exactly: a part of 16 bytes holds four words. Any other length is an error that names both lengths.

```json
"memory": [{"name": "table", "at": "a0", "bytes": 16, "access": "read", "holds": ["0", "1", "2", "4"]}]
```

`matchmark show` and the answers say which part holds given numbers and how many bytes they are:

```text
Inputs: every input with a0 a multiple of 4, in which the parts with given numbers hold them
Memory: the code may use these parts, with the registers as they are at the start:
  16 bytes from a0: read, 16 bytes hold given numbers
```

The JSON answer has them in `givenNumbers`, as `[{"bytes": 16, "part": "16 bytes from a0"}]`. In
[`table-given-numbers`](../examples/table-given-numbers/) a table of 0, 1, 2 and 4 is `different` from the index
itself, and the input in the answer has these numbers. A proof uses the numbers where they give all bytes that a
load reads, so a table of squares is `equivalent` to code that calculates them. Where they give only some of these
bytes, the proof is for all numbers there, and a pair that is the same only because of the given bytes is `unknown`.
Two parts that share a byte and give it different numbers leave no input that counts, and the answer is `unknown`.

## Claims with calls

Format 3 asks about a function that calls others, on RISC-V. [What the answers mean](design/calls.md) is defined for
such a claim, and `matchmark show` prints how the file is understood. `matchmark compare` answers `different` when its
search finds and proves a difference, with what the named functions answer, and `equivalent` when it proves that there
is none. If it finds neither, the answer is `unknown`, with [the reason](design/calls.md#how-a-proof-goes). A
certificate can hold such a claim with a proof made elsewhere, and `matchmark recheck` has the judge decide it as for
any other claim.

```json
{
  "format": 3,
  "processor": "rv32i",
  "function": {"name": "f", "left": "0x00001000", "right": "0x00002000",
               "arguments": ["a0"], "results": ["a0"], "stack": 48},
  "left": [
    {"at": "0x00001000", "code": ["ff010113", "00112623", "7f9010ef", "00c12083", "01010113", "00008067"]}
  ],
  "right": [
    {"at": "0x00002000", "code": ["ff010113", "00112623", "7f9010ef", "00c12083", "01010113", "00008067"]}
  ],
  "calls": [
    {"name": "g", "left": "0x00003000", "right": "0x00004000",
     "arguments": ["a0"], "results": ["a0"], "stack": 32}
  ]
}
```

| Key | Needed | Meaning |
|---|---|---|
| `format` | yes | `3` |
| `processor` | yes | `"rv32i"`, `"rv32im"`, `"rv32ic"` or `"rv32imc"`, as above |
| `function` | yes | The description of the function that is compared |
| `left`, `right` | yes | The pieces of code of each side: the compared function, and called functions whose code is part of the claim |
| `calls` | yes | The descriptions of the functions that are only named. It can be `[]` |

A **piece** has the address of its first byte in `at`, and its `code` in one of the forms above.

A **description** has these keys. Those of the compared function and of a named function are the same:

| Key | Needed | Meaning |
|---|---|---|
| `name` | yes | The name of the function, the same on both sides |
| `left`, `right` | yes | The address of its first instruction on each side |
| `arguments` | yes | Registers that it reads, written as under `mayDiffer` |
| `mayRead` | no | Registers that it perhaps reads |
| `results` | yes | Registers in which it returns something |
| `memory` | no | [Parts of memory](#memory) that it gets from its caller. `access` is `read`, `write`, `fill` or `scratch`. `holds` is an error here |
| `assume` | no | Conditions that hold at each call, written as in format 2, `signed` among them. `apart` names two parts of this description |
| `stack` | no | Bytes below the stack pointer that it uses, from 0 to 4294967295. Without it, 0 |
| `returns` | no | `false` for a function that never comes back. The compared function cannot be one |

Addresses are strings, like the numbers in conditions. The reader also refuses

- two named functions with one name or, on one side, one address,
- a named function that begins inside of a piece of code,
- pieces of code of one side that overlap, have no instructions or go past the last address,
- an `at` of a piece, or a `left` or `right` of a named function, that is not a multiple of four on `"rv32i"` or
  `"rv32im"`, or not a multiple of two on `"rv32ic"` or `"rv32imc"`: a processor does not jump there,
- a compared function at whose address no piece begins,
- a part of memory without bytes, and two parts of one description with one name.

### Variables that moved

Two builds of a program can have a global variable, a constant or a function at another address in each. A claim of
format 3 can say so, as [Moved variables](design/moved-variables.md) defines it. `matchmark show` prints what the file
says, with the registers that hold an address at the call and at the return. `matchmark compare` answers `unknown` for
such a claim and names the variables, because the search and the judge have no proofs about them, and a certificate
cannot hold it.

In this claim `f` passes the address of `counter` to `g`, and `counter` is at `0x9000` on the left and at `0xa000` on
the right:

```json
{
  "format": 3,
  "processor": "rv32i",
  "function": {"name": "f", "left": "0x00001000", "right": "0x00002000",
               "arguments": [], "results": ["a0"], "stack": 48},
  "left": [
    {"at": "0x00001000", "code": ["ff010113", "00112623", "00009537", "7f5010ef", "00c12083", "01010113", "00008067"]}
  ],
  "right": [
    {"at": "0x00002000", "code": ["ff010113", "00112623", "0000a537", "7f5010ef", "00c12083", "01010113", "00008067"]}
  ],
  "calls": [
    {"name": "g", "left": "0x00003000", "right": "0x00004000",
     "arguments": ["a0"], "results": ["a0"], "stack": 32, "addressArgs": ["a0"]}
  ],
  "variables": [
    {"name": "counter", "left": "0x00009000", "right": "0x0000a000", "bytes": 4, "kind": "data"},
    {"name": "names", "left": "0x00009100", "right": "0x0000a200", "bytes": 8, "kind": "constant",
     "addresses": [0, 4]},
    {"name": "on_error", "left": "0x00005000", "right": "0x00006000", "bytes": 64, "kind": "code"}
  ],
  "gp": {"left": "0x00009800", "right": "0x0000a800"}
}
```

| Key | Needed | Meaning |
|---|---|---|
| `variables` | no | What is at another address on each side, or at least is named |
| `gp` | no | The value of `gp` on each side, as `left` and `right`. Without it `gp` has the same value on both sides |
| `addressArgs` in a description | no | Registers in `arguments` or `mayRead` that hold an address at the call |
| `addressResults` in a description | no | Registers in `results` that hold an address at the return |

An entry of `variables` has these keys:

| Key | Needed | Meaning |
|---|---|---|
| `name` | yes | The name, the same on both sides |
| `left`, `right` | yes | The address of its first byte on each side |
| `bytes` | yes | The number of its bytes, from 1 to 4294967296, the same on both sides |
| `kind` | yes | `"data"`, which the code may read and write; `"constant"`, which the code may only read; or `"code"`, such as a function, of which only the address counts |
| `addresses` | no | Where the words of 4 bytes that hold an address begin, counted in bytes from the start |

The reader also refuses

- two variables with one name, or that share a byte on one side,
- a variable that goes past the last address, or has a byte in a piece of code of its side. So a function whose code
  is part of the claim cannot be named as a variable,
- a variable of the kind `data` or `constant` in which a named function begins; its kind has to be `code`,
- `addresses` in a variable of the kind `code`, a word that does not fit into its variable, and two words that share a
  byte. A word can begin at any byte,
- a register in `addressArgs` that is neither in `arguments` nor in `mayRead`, and one in `addressResults` that is not
  in `results`.

## Armv6-M claims

Arm code is a list of halfwords (16-bit values) written as four hexadecimal digits, or a binary file with the
low byte first. A 32-bit instruction occupies two list entries; the Arm model does not cover such
instructions. Registers are `r0` through `r12`, `sp` (`r13`) and `lr` (`r14`). The program counter `pc`
(`r15`) is not a register in a claim. Ranges such as `r0-r3` are accepted in `mayDiffer`.

Whole-register `equals` and `below` conditions use strings as above. A bit condition uses a number
from 0 to 31 and a numeric 0 or 1, for example `{"register": "lr", "bit": 0, "equals": 1}`.
A flag condition uses `N`, `Z`, `C` or `V`, for example `{"flag": "C", "equals": 1}`.
Arm claims have no `signed` condition ([planned](../tasks/arm-signed-arguments.md)).
`compareFlags` is a boolean; if omitted, flags may differ.

A return requires bit 0 of `lr` to be one when `bx lr` runs, and bit 0 of `Rm` for `bx Rm`. Put that condition in the
claim yourself: Matchmark never adds it. If even `lr` inputs count, the code cannot return for every permitted input
and there can be no `equivalent` verdict. When that is the only obstacle that the search finds, the answer names the
missing condition. Code that writes `lr` with `mov` or `add` returns to the value it wrote, so there the lowest bit
of that value counts, and the answer says so. The code is entered in Thumb state, the only instruction set state that
Arm Cortex-M processors have. See [State and results](design/cortex-m.md#state-and-results) for what is not modeled
about exceptions.

A processor always holds a multiple of four in `sp`, but a claim allows every value there at the start.
The search for differences tries only multiples of four. If two pieces of code differ only when `sp` is
not one, the answer is `unknown` and names the two conditions that rule such values out:
`{"register": "sp", "bit": 0, "equals": 0}` and `{"register": "sp", "bit": 1, "equals": 0}`. With
them, the answer can be `equivalent`. Code such as `mov r0, sp`, `movs r1, #3` and `ands r0, r1` leaves 0 in
r0 on a processor, and in a claim only with these two conditions.

For an ordinary Arm function, `"mayDiffer": ["r2", "r3", "r12", "lr"]` is a starting point;
include or exclude registers according to the function and its calling convention. The return
address at the end is always compared, even when `lr` is listed. Flags normally do not count after a call.
See the
[procedure call standard](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst).
`compare` gives both verdicts, `equivalent` and `different`, for Arm claims.

`ldr Rt, [pc, #4 * i]` loads a word behind the code, and which word it reads depends on where the code
starts. `"align": 4` says that both pieces of code start at a multiple of four, as a function that loads
such words does when an assembler or linker places it. The value can only be the number 4; any other value,
and the key in a RISC-V claim, is an error. The key is written back only when it is set, and the certificate
of an `equivalent` verdict states it. Without `align`, the load is not covered in either piece of code: the
answer is `unknown`, and it names the instruction and the missing key. Add the key only if both functions
really start at a multiple of four; in a function that does not, the load is not covered. A load whose word
is not completely in the listed code is not covered either. See
[Words behind the code](design/cortex-m.md#words-behind-the-code).

## What to put under `mayDiffer`

The calling convention decides which registers a caller may still rely on after the call. In the
usual RISC-V convention these are not among them, so two versions of a function may leave different
values there:

```json
"mayDiffer": ["a1-a7", "t0-t6"]
```

Leave out `a1` if the function returns a 64-bit value, because its upper half is in `a1`. `ra` may
be listed too: the address that the code returns to is always compared by itself.

## Lines below `equivalent`

An `equivalent` verdict is about the claim as written. A condition or a list of registers can leave it with little to
say, and `compare` adds a line when it sees a sign of that. The lines change neither the verdict nor the exit code.

```text
No trial run got to instruction 2 of the left code.
No trial run got to instructions 4 to 7 and 9 of the right code.
Neither side writes anything that is compared.
```

Instructions are counted from 1 on each side. `compare` runs both sides on many inputs that meet the conditions, and
the first kind of line names the instructions that none of those runs got to. That does not show that no input gets
there: the trial runs may have missed it. Code that nothing leads to, such as code behind a `ret` or a `bx lr`, is
named too. Words that Arm code loads with `ldr` and does not run are not instructions and are not named, nor is the
halfword of padding that aligns them. Look at the conditions under `assume`. One that no input meets on one side of
a branch makes the proof say nothing about that side.

The second kind of line says that, as far as the instructions show, neither side writes a register, a flag or memory
that the two sides are compared in. Look at `mayDiffer`, at `compare` under `arm` and at the `access` of each part
under `memory`. A write to `ra` or `lr` counts even if it is listed, because the address that the code returns to is
always compared. A store counts if the claim has a part with the access `write`, or a part with `read` and a part
with `scratch` that are not kept apart. A missing line does not show that anything compared changes: an instruction
can write the value that was there before. A claim with calls gets neither line.

`recheck` does no trial runs, so it can add the second line only. With `--json`, the numbers are under
`noTrialRunReached`, as `left` and `right`, and the second line is `"nothingComparedIsWritten": true`.

## Mistakes are errors

Matchmark never guesses what was meant. An unknown key, a key given twice, a number that does not
fit or a range that runs backwards is an error, and so is a file that is missing.

If no input meets the conditions, the answer is `unknown`: nothing can be said about code that is never run. The reason
names the conditions that contradict each other and leaves out all others, for example
`no input meets the conditions a0 = 0x00000010 and a0 below 0x00000008 (unsigned)`. The answer is also `unknown` if the
search finds no input that meets the conditions, but there may be one. The reason then says that.

## From compiled functions

`matchmark claim` extracts a named function from two 32-bit, little-endian (lowest byte first) RISC-V
ELF files (object files or linked programs). Write its output to a file:

```sh
matchmark claim old.o new.o --function example > claim.json
matchmark show claim.json
matchmark compare claim.json
```

If that does not work, the reason goes to standard error, and the output file stays empty.

When a file is not one that `claim` can read, the reason names the processor it is for, for example
`this file is for AArch64 (ELF machine 183)`, says that `claim` reads 32-bit little-endian RISC-V files,
and links [the guide for adding a processor](adding-a-processor.md). A file with 64 bits, or one
that stores the highest byte of a number first, is named the same way.

Each file needs a symbol table with a unique, defined function of that name and a nonzero size.
The command rejects code that still needs relocation by the linker, including branch relocations.
Compile with `-mno-relax` or use a linked program to resolve them. It does not run a linker or
fetch code from other files. The generated claim accepts every register input, except for the condition on `sp`
of a [stack frame](#the-stack-frame), and allows `a1-a7` and `t0-t6` to differ, as for an ordinary function that
returns one 32-bit value under the usual 32-bit calling convention (ILP32). For a 64-bit return, remove `a1`
from `mayDiffer`; for a function that returns nothing, you may add `a0` to it. Edit the claim for a different
calling convention or assumptions. A function that calls or jumps to another one gets a
[claim with calls](#functions-with-calls), which has other keys.

An argument with fewer than 32 bits arrives in a register of 32 bits, and the caller
[fills the rest](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-cc.adoc#integer-calling-convention):
with zeros for `unsigned char`, `unsigned short` and plain `char`, and with copies of the sign bit for `signed char`
and `short`. The generated claim does not know these types, so an answer `different` can name an input that no caller
passes. For an unsigned argument, add a condition: `{"register": "a0", "below": "0x100"}` for 8 bits, with `"0x10000"`
for 16 bits and `"2"` for `bool` ([example](../examples/byte-argument/)). For a signed argument, add
`{"register": "a0", "signed": 8}` for `signed char` and `{"register": "a0", "signed": 16}` for `short`
([example](../examples/signed-byte-argument/)). The claim then needs `"format": 2`.

The generated claim names `"rv32i"`, `"rv32im"`, `"rv32ic"` or `"rv32imc"` to cover both files.
The ELF header indicates 16-bit instructions; the `.riscv.attributes` section names multiplication
and division extensions. A file without that section does not add multiplication or division. If the
code of such a file multiplies or divides, change the name to `"rv32im"` or `"rv32imc"`.
The code may contain instructions that the model does not cover. If an input gets to one, the answer
cannot be `equivalent`. Inspect the claim with `show` before relying on the answer.

### The stack frame

A compiled function can keep registers and variables in a stack frame, the memory below the address in `sp`. If the
code lowers `sp` by constants, the generated claim names that memory, in format 2:

```json
"memory": [{"name": "stack", "at": "sp", "offset": -16, "bytes": 16, "access": "scratch"}],
"assume": [{"register": "sp", "multipleOf": 16}]
```

The size is the distance from the `sp` of the start down to the lowest point that `sp` gets to on any path, and the
larger one if the two sides differ. Constants that are added to `sp` are followed, and so are copies of such an address
in another register, such as a frame pointer from which `sp` is restored. If the code of either side changes `sp` in
another way (it adds a register to it, or loads a value into it), or gets to one instruction with two different values
of `sp`, the claim names no frame. A path is followed until it returns, leaves the code or gets to an instruction that
the model does not cover, except for `auipc` and `fence`. A claim for code that does not move `sp` names no memory and
has no condition.

`matchmark show` lists the frame and the condition, and so do the answers of `compare`. In JSON they are the keys
`memory`, such as `[{"access": "scratch", "part": "16 bytes from sp - 16"}]`, and `assume`, such as
`["sp a multiple of 16"]`. An answer about any RISC-V claim
of format 1 or 2 that names memory has these keys.

An answer about such a claim takes for granted that

- `sp` is a multiple of 16 when the function is entered, as the
  [calling convention](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-cc.adoc#integer-calling-convention)
  says.
- the stack has room for the frame: these bytes are memory that nothing else uses while the function runs.
- nothing reads the frame after the function has returned, so its bytes are not compared. Code that hands out an
  address in its frame and expects the value to stay there is not covered by this.

Nothing at or above the `sp` of the start is part of the frame. A function that stores to its caller's stack, or
gets arguments there, needs a claim that names those bytes. `sp` itself is compared at the end, as every register
that `mayDiffer` does not list.

### Functions with calls

If the code of one side calls another function or jumps to one, the claim has [format 3](#claims-with-calls). The
symbol tables tell which function an address belongs to:

- A function that both files have under one name is only named, in `calls`. The claim does not contain its code, and an
  answer takes for granted that both sides get the same function: [compare it](#two-builds-of-a-program) by itself.
- The code of a function that only one file has becomes another piece of code of that side, and so does the code of a
  part that the compiler split off, such as `parse.cold` or `parse.part.0`. The functions that this code calls are
  treated in the same way.

The descriptions come from the code of both files, and nothing behind a call of a function that never comes back is
followed:

| Key | What `claim` writes |
|---|---|
| `arguments` | The registers `a0` to `a7` that the function reads before it writes to them, itself or through the functions that it calls. For a named function, in both files |
| `mayRead` | Those that it perhaps reads: only in one of the files, behind a call to code that the file does not have, or all eight if it is that code. An argument that is an address in the stack of the caller is here too, because [the two stacks can be at different places](design/calls.md) |
| `results` | `a0` for the compared function. For a named function, `a0` and `a1` if one of the sides reads or returns them after a call |
| `memory` | The words above `sp` that the function uses, with `scratch`: arguments that did not fit into registers |
| `returns` | `false` for a named function if its code shows, in both files, that it never comes back: every path from its first instruction ends in a loop or in a call of such a function. A jump to an unknown place, and code that the file does not have, count as a return |
| `stack` | For the compared function and for each named one, the most that it can need together with everything that it calls. If that cannot be told, 4096 is counted: for a function that calls itself, one whose `sp` cannot be followed, and one whose code the file does not have |

Look at the claim with `show`, and add what the code does not tell:

- the memory behind a pointer, such as a variable of the caller whose address is an argument, and global variables,
- `a1` in the `results` of the compared function if it returns 64 bits, or no results if it returns nothing,
- `"returns": false` for a function that never comes back, if its code does not show it,
- more `stack` for a function that calls itself more often than 4096 bytes allow.

Four things are errors, and no claim is written: a call to an address where no function begins, a call to a function
that only one file has and whose code cannot be read, a call that the linker still has to fill in, and descriptions
that the reader of claim files would refuse. The reason has the address of the call. The model covers calls with `jal`.
A linker makes these from the calls of a compiler unless `-mno-relax` or `--no-relax` is given, for functions that are
at most 1 MiB apart.

## Two builds of a program

[Two builds of a real firmware](firmware-trial.md) shows what it says about a whole kernel.

`matchmark builds old.elf new.elf` lists named functions and compares loaded data:

```text
changed                     calculate
same code                   lookup
data differs: .rodata, variables
```

`same code` means the instructions match and are covered; it is not a proof. Two calls or jumps match if they lead to
the same function, also over another distance: a function with a line of its own in the list, or the same place inside
of a function that is `same code` itself. `changed` means the instructions differ, or two calls lead to different
functions. `only in old` and `only in new` identify missing names. `duplicate` means a name
is defined more than once. `part of a function` is [rarely used code](#parts-that-the-compiler-split-off) that the
compiler split off from another function. `unreadable` gives the reason a function cannot be read. `same words but
not covered` identifies equal instructions whose meaning may depend on their location or is not covered. Code that ends
with a call has to go on behind it, so it is one of those, unless the called function
[never comes back](#functions-with-calls).

With `--claims DIR`, the command creates a claim for each changed function in a new or empty folder,
then compares it. For example, `matchmark builds old.elf new.elf --claims claims` can print:

```text
changed, equivalent         clear  (claims/clear.json)
only in new                 extra
same code                   main
changed, unknown            parse  (claims/parse.json)
    instruction 1 of the left code, 00052503, uses memory, and the claim names none
changed, different          sum  (claims/sum.json)
    With all registers 0:
      a0 is 0x00000001 after the left code and 0x00000002 after the right code
    Inputs: every input
    Compared: the return address and all registers except a1-a7, t0-t6
    Proof accepted by: Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda
data is the same
```

`--seconds N` sets the search time per changed function. The default claims allow registers `a1` to `a7`
and `t0` to `t6` to differ, and name the [stack frame](#the-stack-frame) and the [functions that are
called](#functions-with-calls). A load or store of other memory gives `unknown` until the user adds the
memory it uses to its claim. Inspect and edit each saved claim before using it for another comparison.

### Parts that the compiler split off

GCC moves rarely used code of a function `parse` to a part of its own, `parse.cold`. It uses the stack frame of `parse`
and jumps back into it, so an answer about the part alone would say nothing. It counts as code of `parse`:

```text
changed                     parse
part of a function          parse.cold: belongs to parse
```

If only the part changed, `parse` is `changed`, and the claim about `parse` has the code of both. The line of the part
does not count in the exit code, there is no claim about it, and rules for it change nothing.

A name with `.cold` is not enough. In each program that has the part, `parse` is a function that gets to it by jumps and
branches, and nothing else in the code of a function leads there. If this is not so, the part is listed as other
functions are.

### Rules for the claims

`--rules FILE`, together with `--claims`, sets `mayDiffer`, `assume` and `memory` of the claims. The file is
a JSON object with `all`, for every function, and `functions`, for single functions by name. Both are optional.
This file says that every function may write a byte behind `a0`, in addition to its stack frame, and that `parse`
reads a word behind `a1` too:

```json
{
  "all": {"addMemory": [{"name": "out", "at": "a0", "bytes": 1, "access": "write"}]},
  "functions": {
    "parse": {
      "assume": [{"register": "a1", "multipleOf": 4}],
      "addMemory": [
        {"name": "out", "at": "a0", "bytes": 1, "access": "write"},
        {"name": "input", "at": "a1", "bytes": 4, "access": "read"}
      ]
    }
  }
}
```

| Key | Meaning |
|---|---|
| `mayDiffer` | As in a claim file ([above](#the-keys)) |
| `assume` | As in a claim file, with the conditions of [format 2](#memory) |
| `memory` | [Parts of memory](#memory) that take the place of those of the default claim, which are the stack frame |
| `addMemory` | Parts of memory in addition to those of `memory`, or to the stack frame if there is no `memory` |

A part of the rules cannot say which numbers it [`holds`](#given-numbers). Add them to the written claim. A key of a
function replaces the whole key of `all`, so `[]` removes it. A key that the function does not have comes from `all`.
A key that neither has is as `matchmark claim` writes it: `mayDiffer` is `a1-a7` and `t0-t6`, and the conditions and
the memory are those of the [stack frame](#the-stack-frame), if it has one. So `memory` with other parts takes the
frame away, and keeps its condition on `sp` unless the rules give `assume` too.

If `addMemory` has parts and there is no `memory`, the claim of a function with a stack frame has

- the frame, and after it the parts of `addMemory`,
- the condition on `sp` of the frame, also if the rules give `assume`, even `[]`. A condition of the rules on `sp`
  counts in addition. If no value of `sp` meets both, the answer is `unknown`.
- an `apart` condition between the frame and each added part that is at another register than `sp`. The frame is
  memory that [nothing else uses](#the-stack-frame), so a buffer of the caller has no byte in it.

A part at `sp` has no such condition: its `offset` says where it is. If it shares bytes with the frame, those bytes
are compared unless both parts are `scratch`. To allow a part behind another register to share bytes with the
frame, give all parts under `memory`, with the frame among them. A function without a frame gets the parts of
`addMemory` and no further condition.

The `apart` conditions of the rules name parts of the rules, from `memory` and `addMemory` together, so no two of
these can have one name. The frame has no name there.

A claim has the code and the processor that it would have without rules. The fields that rules give are written
out as Matchmark writes claim files: each register by itself, numbers in hexadecimal and the parts of memory
under the names `part1`, `part2` and so on. The format is `2` if the claim has memory or conditions of format 2.

In [the claim about a function that calls others](#functions-with-calls) the rules describe the compared function. The
descriptions of the functions that it calls still come from the code.

- `mayDiffer` gives the `results`: all of `a0-a7` and `t0-t6` that it does not name. A result that the function may
  leave as it was is also one of the `arguments`. The return address is never compared. The other registers have to be
  kept, so with one of `sp`, `gp`, `tp` and `s0-s11` in `mayDiffer` there is `no claim`, and the line says why.
- `memory` takes the place of the arguments on the stack.
- `addMemory` comes after them. The frame is the `stack` of the claim and no part of memory, so no conditions are
  added: a call with a part in the free stack does not count.
- `assume` is the `assume` of the function.

Rules with a mistake give the answer `error` and exit code 3, with the place of the mistake, before any claim
is written. That is what happens with an unknown key, a wrong type, a condition or part of memory that a claim
file would not take, a name that neither program has, or a file that is missing or is not JSON. `all` has to be
valid by itself, and the rules of a function together with the keys that it takes from `all`. So an `apart`
condition of `all` needs its two parts in the `memory` or `addMemory` of `all`, and in those of every function that
has its own and takes the conditions of `all`.

`--json` and `--markdown` write the whole result when it is complete, with or without `--claims`. They say
what the text says, and the exit code is the same. The two cannot be used together.

`--json` prints one object:

```json
{"data":{"differing":[]},"exitCode":1,"functions":[
  {"answer":"unknown","category":"changed","claim":"claims/parse.json",
   "details":["instruction 1 of the left code, 00052503, uses memory, and the claim names none"],
   "name":"parse"},
  {"category":"same code","name":"main"}],
 "outside":[]}
```

| Field | Content |
|---|---|
| `exitCode` | The exit code of the command |
| `functions` | One object for each function name |
| `name` | The name as the file gives it |
| `category` | `only in old`, `only in new`, `same code`, `same words but not covered`, `changed`, `duplicate`, `unreadable` or `part of a function` |
| `reason` | Why the function is `unreadable` or `same words but not covered`, or the function that a part belongs to |
| `answer` | With `--claims`, for a changed function: `equivalent`, `different`, `unknown`, `error` or `no claim` |
| `claim` | The path of the claim file, if one was written |
| `details` | The lines that the text shows under an answer other than `equivalent`, or why there is no claim |
| `data` | `differing`: the names of the data that differ. Or `notCompared`: the reason |
| `outside` | One line for each difference outside the functions and the data |

`--markdown` prints the exit code, a table that counts the functions in each category, the functions of
each category, and the lines about data and other code. Everything that comes from a file stands in a block
of code, with `?` for each control character, as in text. If the command cannot do its work, both formats
print the answer `error` and the reason, as `matchmark compare` does.

With `--claims`, the exit code is 1 if a function is different, otherwise 3 if an answer is an error,
otherwise 2 if a function or other compared part is not known to be the same, and 0 if all are the same.
An equivalent answer counts a changed function as the same for this purpose.

`data differs` can mean a changed table number, another variable at an address used by code, or data
that moved. Compiler-generated names such as `f.constprop.0` can have another number in another build.

Code without a function symbol, and code past the size of a symbol, is not listed. If one of the files has
such code, or padding other than zeros between functions, its code sections have to be the same byte for
byte, and the line `there is code outside the functions, and these sections differ` names those that are
not. `entry address differs` means that the two programs do not start at the same address. Data is not
compared in an object file if the linker still changes it, and neither is code outside the functions.

Not compared: sections that are not loaded, the program headers (the table that tells a loader what goes
where in memory) and the header apart from the entry address. A character in a name that could start a
line or move the cursor is shown as `?`.

Without `--claims`, the exit code is 0 only for the same covered code and data with no other difference
that is listed here, 2 for other comparisons, and 3 for an error.
