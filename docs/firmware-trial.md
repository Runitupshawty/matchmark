# Two builds of a real firmware

What does [`matchmark builds`](claim-file.md#two-builds-of-a-program) say about a whole firmware that is built once
for speed and once for size? All 1889 changed functions get `unknown`. No function gets `equivalent` or
`different`. The main reason is that the claims of the version that was measured name no memory, and compiled
functions keep registers on the stack.

## The firmware

[LK](https://github.com/littlekernel/lk) (Little Kernel) is an MIT-licensed kernel that devices start and run on,
with its own C library, so GCC without a C library builds it.

- Version: commit `7f6c6fee25ab07a147cb2a7e537eaada4b1d1336`
- Source archive:
  [`7f6c6fee….tar.gz`](https://github.com/littlekernel/lk/archive/7f6c6fee25ab07a147cb2a7e537eaada4b1d1336.tar.gz),
  SHA-256 `03a99543c845038ee269645c41a707477c29702343d57ae76d4097e5826cb7c4`
- Project that is built: `qemu-virt-riscv32-test`, a kernel with a shell, file systems, a network stack and tests
  for QEMU's RISC-V machine
- Compiler: `riscv64-elf-gcc` (GCC) 16.2.0 with GNU Binutils 2.47, as in the [examples](../examples/README.md), and
  GNU Make 3.81, on macOS
- Matchmark: 0.1.0 at commit `c2feb2f`, with Lean 4.37.1

## Build it twice

Download the archive first. The builds and the comparison need no network. Run these commands in a folder that holds
only the archive, saved as `lk.tar.gz`:

```sh
shasum -a 256 lk.tar.gz
libgcc=$(riscv64-elf-gcc -march=rv32im -mabi=ilp32 -print-libgcc-file-name)
for level in O2 Os; do
  mkdir $level
  tar xzf lk.tar.gz -C $level --strip-components=1
  make -C $level -j4 qemu-virt-riscv32-test TOOLCHAIN_PREFIX=riscv64-elf- \
    ARCH_COMPILEFLAGS='-march=rv32ima_zicsr_zifencei -mabi=ilp32' \
    ARCH_OPTFLAGS=-$level RISCV_FPU=false LIBGCC=$libgcc
done
```

The two builds differ in `ARCH_OPTFLAGS`, which is `-O2` or `-Os`. The other settings keep the code close to RV32I:

- `-march` leaves out the 16-bit instructions, and `RISCV_FPU=false` the floating point.
- `M` (multiply and divide) stays, because LK's startup code multiplies. Matchmark covers it, so the claims name
  the processor `rv32im`.
- `A` (atomic instructions), `Zicsr` (system registers) and `Zifencei` stay, because LK cannot be built without
  them. Matchmark does not cover them.
- `LIBGCC` is named because GCC has no library of its own for `rv32ima`; the one for `rv32im` fits.

## Compare

With `matchmark` built from the commit above, and `M` set to a folder with this repository:

```sh
matchmark builds O2/build-qemu-virt-riscv32-test/lk.elf Os/build-qemu-virt-riscv32-test/lk.elf \
  --claims claims --seconds 60 --json > answers.json
python3 $M/tools/count_builds.py answers.json
```

`matchmark builds` ends with exit code 2. The search has 60 seconds for each changed function, which is what
`matchmark` uses by itself. One function after the other, the comparison takes about 20 minutes on a computer with
18 cores that runs other work. Two runs give the same category and answer for every function, and the same reason
but for its numbers: a reason that counts trial runs has other counts from run to run.

## What it says

```text
functions: 2443
exit code: 2

categories: 2443
  1889  changed
   307  only in new
   142  same code
    44  only in old
    40  same words but not covered
    21  duplicate

answers: 1889
  1889  unknown

unknown, by the reason: 1889
  1822  an instruction, uses memory, and the claim names none
    56  In N trial runs both sides gave the same results, and in N a side used memory that the claim does not let it use. There is no proof that the results are always the same.
     8  the model does not cover an instruction
     2  In N trial runs both sides gave the same results, and in N a side did not return within N steps, and in N a side used memory that the claim does not let it use. There is no proof that the results are always the same.
     1  In N trial runs both sides gave the same results. There is no proof that the results are always the same.

same words but not covered, by the reason: 40
    15  a call
    14  a jump through a register, not a return
     5  a system instruction
     4  a fence
     2  an atomic instruction

unknown, by what the code has: 1889
  1881  a load or store through sp
  1586  a load or store through another register
  1496  a call
  1237  a branch or jump back
   507  a jump out of the function
   170  a system instruction
    55  a fence
    55  a jump through a register, not a return
    38  an atomic instruction
     9  of these loads and stores only through sp, and no call, system, fence or atomic instruction

different:

data differs: .bss, .data, .rodata, .sbss, .sdata, apps, commands, fs_impl, lk_init, variables
there is code outside the functions, and these sections differ: .text
```

The reason of an answer is the first thing that stops it. The part "by what the code has" says what else is in
the code of the two sides, and one function can be counted in several of its lines.

## What stands in the way

| What | Where it is handled |
|---|---|
| Stack frames (1881 functions) | `matchmark` [names the stack frame](claim-file.md#the-stack-frame) in claims from compiled files |
| Memory behind other registers (1586) | A user names it with [`--rules`](claim-file.md#rules-for-the-claims) |
| Calls, and jumps to another function (1496 and 507) | `matchmark` [names the functions that are called](claim-file.md#functions-with-calls) in claims from compiled files. There are tasks for [proofs](../tasks/prove-calls.md), and for [proofs with branches and loops](../tasks/prove-calls-in-loops.md) |
| Addresses of variables and constants that moved | [Code whose global variables moved](../tasks/moved-variables.md) |
| System, fence and atomic instructions | The model does not cover them |

## With the stack frame named

Nine functions use memory only for a stack frame of 16 bytes, and have no call, no jump out, and no system, fence
or atomic instruction. These commands name the frame in their claims and ask again:

```sh
names='copysign fdt_header_size_ get_panic_fd isblank iscntrl isxdigit minip_get_hostname strerror
  testnetif_peer_mac'
python3 - $(echo $names) <<'END'
import json, sys
for name in sys.argv[1:]:
    with open(f'claims/{name}.json') as file:
        claim = json.load(file)
    claim.update(format=2, assume=[{'register': 'sp', 'multipleOf': 16}],
                 memory=[{'name': 'stack', 'at': 'sp', 'offset': -16, 'bytes': 16, 'access': 'scratch'}])
    with open(f'claims/{name}.json', 'w') as file:
        json.dump(claim, file)
END
for name in $(echo $names); do echo "$name: $(matchmark compare claims/$name.json | head -1)"; done
```

Five are `equivalent`: `copysign`, `fdt_header_size_`, `isblank`, `iscntrl` and `isxdigit`.

Four are `different`. Each of these differences is real under what the claim says: the two sides leave another
number in `a0`. The number is the address of the same thing, which lies at another place in the other program:

| Function | What `a0` points to |
|---|---|
| `get_panic_fd` | the variable `panic_fd.2` |
| `minip_get_hostname` | the variable `minip_hostname` |
| `strerror` | a text in the constant data |
| `testnetif_peer_mac` | the variable `tn_peer_mac`, found through `gp` |

A linker may put these at any place. The claim lacks that the two addresses name the same thing, so the answer is
right about the claim and does not show a fault in either build. The claim also takes `gp` to be the same on both
sides, and the two programs set it to different numbers.

## With calls

`matchmark` compares calls by the function that they lead to, and writes claims about functions with calls. On the same
two programs, `matchmark builds` without `--claims` then counts

```text
categories: 2443
  1747  changed
   307  only in new
   288  same code
    44  only in old
    36  same words but not covered
    21  duplicate
```

So 142 of the functions that were `changed` differ only in how far away the functions are that they call.
`matchmark claim` writes a claim for each of the 1747: 1566 with calls and 181 without. In 637 of them, the
code of a function that one of the programs lacks, or of a part that the compiler split off, belongs to the claim.

For 40 of them, taken evenly from the list, `matchmark compare --seconds 3` gives 30 times `unknown` and 10 times
`different`. In nine of the ten, the two sides pass or return the address of a variable or a text, which lies at another
place in the other program. In the tenth, `term_out_printf`, one build calls `term_out_vprintf` and the other has the code
of that function in its place.

## What is not compared

- 307 functions are only in the `-Os` build and 44 only in the `-O2` build.
- 21 names stand for more than one function.
- 142 functions have the same code in both builds, or 288 if calls of the same function count as the same. No proof
  is made about them.
- 40 functions have the same words, and their meaning is not covered.
- The data and the code outside the functions differ, as the last two lines of the counts say. `matchmark builds`
  names the parts and does not compare what they mean.
