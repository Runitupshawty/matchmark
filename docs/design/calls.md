# Calls

What the answers mean for a function that calls others ([milestone 5](../roadmap.md#5-everyday-use)). The
definitions are in [`Matchmark/Trusted/Calls.lean`](../../Matchmark/Trusted/Calls.lean), next to [the
statement](../../Matchmark/Trusted/Claim.lean) for code without calls. Claim files, the search and the judge
do not use them: a function with a call gets `unknown`.

The two versions of the code are called the left and the right side.

## Two kinds of called functions

- **Its code is part of the claim.** The run goes through it. A call puts the address behind itself into
  `ra`, and the `ret` of the called function has to lead back there. A function that calls itself is no
  special case.
- **It is only named,** and the claim describes it. The call is an *event*: the function can do anything
  that fits the description, and both sides go on with the same unknown answer. A call into a shared library
  is such a call.

A call is `jal ra`, its 16-bit form `c.jal`, or a jump to the first byte of a function that is only named.
Compilers write such a jump instead of a call and a `ret` when the call is the last thing that a function
does.

## The description of a function

| Field of `Function` | Meaning |
|---|---|
| `name` | The same on both sides. The functions are matched by their names, because a new build has them at other places |
| `left`, `right` | The address of its first instruction on each side |
| `args` | Registers that it reads |
| `mayRead` | Registers that it perhaps reads, such as `a1` if nothing tells how many arguments it has |
| `results` | Registers in which it returns something |
| `memory` | Parts of memory that it gets from its caller |
| `assume` | Conditions for the registers. They have to hold at each call |
| `stack` | How many bytes below the stack pointer it uses, together with the functions that it calls |
| `returns` | `false` for a function that never comes back, such as `abort`. A call of it ends both runs |

The function that is compared has the same kind of description. So a proof about `g` can be used in every
claim that only names `g`.

A part of memory begins at a register plus a number and has a size, such as the 4 bytes at `a0`, or the 4
bytes at `sp` for the ninth argument. Its use says what counts:

| Use | At the call | After the call | Example |
|---|---|---|---|
| `read` | Same bytes on both sides | As before | `print(&text)` |
| `write` | Same bytes on both sides | Unknown, the same on both sides | `increase(&counter)` |
| `fill` | Can differ | Unknown, the same on both sides. The function writes every byte and reads none before | `read_sensor(&value)` |
| `scratch` | Same bytes on both sides | Unknown, can differ | Arguments on the stack |

Bytes that no code gives a value, such as the padding in a `struct`, are left out by naming the parts around
them.

## Two stacks

The two sides keep different numbers in their stack frames, so a local variable has another address on each
side. Each side therefore has a stack of its own, a range of addresses, and `equivalent` holds for every
place of the two ranges. A number that is calculated from the stack pointer is another one on each side. It
can never pass for the same argument, for the same result or for the same number in memory outside of the
stacks.

If the address of a local variable is an argument, the claim names the bytes behind it in `memory`, and
leaves the register out of `args`. This says that the function uses the address only to get to these bytes.

At the start and at each call (`Function.Ready`):

- the stack pointer is a multiple of 16,
- it is inside of the stack, with at least `stack` bytes below it,
- no byte of a named part is below it,
- the conditions in `assume` hold.

Memory outside of both stacks belongs to both sides. It is the same at the start, it has to be the same at
each call, and a call can change any of it.

## At a call, and after it

`Function.Alike` says that the called function cannot tell the two sides apart:

- The registers in `args` and `mayRead`, and `gp` and `tp`, have the same values.
- The named parts have the same bytes, except for those with the use `fill`.
- Two parts that overlap on one side overlap in the same way on the other.
- Memory outside of both stacks is the same.

`Function.Answers` says what both sides know after it:

- `sp`, `gp`, `tp` and `s0` to `s11` are as before. So is the stack from the stack pointer on, except for
  the parts that the function may write to.
- The registers in `results` have the same unknown values on both sides, and so do the named parts, except
  for those with the use `scratch`, and all memory outside of both stacks.
- Everything else is unknown and can differ: the other registers, what is below the stack pointer, and
  `scratch` parts.

Each call can answer something else, even with the same arguments. So nothing has to be known about what a
function remembers from one call to the next.

## The answers

**`equivalent`** (`Claim.Equivalent`): at least one input meets the conditions. For every place of the two
stacks, for every two states at the start that the compared function cannot tell apart, and for everything
that the named functions can answer, both sides make the same calls in the same order, and each called
function cannot tell the sides apart. Then both return, each to its own caller, with answers that fit the
description of the compared function. A side that goes on calling forever does not return.

**`different`** (`Claim.Different`): for one stack, one state at the start and certain answers of the named
functions,

- one side calls a function, and the other side calls another one or returns, or
- both call the same function with another value in `args`, or with other bytes in a part that it reads, or
- both return, with another value in a register or a byte that counts, or to another address.

The answers of the named functions are a part of what is shown, as in "if `g` returns 5". Both sides get the
same from each call, also in registers and bytes that do not count.

**`unknown`** is the answer for a difference that perhaps does not count: in a `mayRead` register, in memory
that the description of the called function does not name, or in an address in the stack. The reason names
the call and the place.

[`Matchmark/Prove/Calls.lean`](../../Matchmark/Prove/Calls.lean) proves that no claim gets both verdicts,
and that the same code, at the same addresses on both sides, is never `different`.

## What the answer takes for granted

The description of a function that is only named is a condition of the answer. The answer lists it for each
of them. For the same arguments, memory and earlier calls, on both sides, `g`

- returns, with the same values in `results`, in the named parts and in memory outside of the stacks,
- leaves the registers and the stack of its caller as described above,
- depends on nothing else, such as other registers, or an address in the stack that it gets,
- writes every byte of a `fill` part, and needs at most `stack` bytes of stack.

The theorem `Claim.Equivalent.meets` says what follows. If every named function meets its description on
both sides, then the compared function meets its own when they all run together. In the other direction, an
`equivalent` for `g` is a proof that `g` meets its description.

## Examples

[`Tests/Calls.lean`](../../Tests/Calls.lean) has the machine code of these pairs and proves each answer.

| Left | Right | Answer |
|---|---|---|
| `return g(2 * x) + 1;` with a shift | The same with an addition, and with a larger stack frame | `equivalent` |
| `g(); h();` | `h(); g();` | `different` |
| `g();` | Nothing | `different` |
| `int x = 5; g(&x);` | `int x = 7; g(&x);` | `different` |
| `g(…, 5);` with the 5 on the stack | `g(…, 7);` | `different` |
| `int x = 5; g(&x); return x;` | `int x = 5; int y = x; g(&x); return y;` | `different` |
| A number stays in the stack frame during `g();` | It stays below the stack pointer | `different` |
| `return g(1);` with the code of `g`, which adds 1 | `g` adds 2 | `different` |
| A stack pointer that is no multiple of 16 at the call | The same code | Not `equivalent` |

## How a claim names a function

In a claim file each side has its pieces of code with their addresses. The compared function and each
function that is only named have an entry of the same form:

```json
{
  "format": 3,
  "processor": "rv32i",
  "function": {"name": "f", "left": "0x00001000", "right": "0x00002000",
               "arguments": ["a0"], "results": ["a0"], "stack": 64},
  "left": [{"at": "0x00001000", "code": ["ff010113", "…"]}],
  "right": [{"at": "0x00002000", "code": ["fe010113", "…"]}],
  "calls": [
    {"name": "g", "left": "0x00003000", "right": "0x00004000",
     "arguments": ["a0"], "results": ["a0"], "stack": 32,
     "memory": [{"name": "value", "at": "a1", "offset": "0x0", "bytes": 4, "access": "fill"}]}
  ]
}
```

`matchmark claim` writes such a file from two compiled programs (ELF files):

- The symbol table of a program has the name and the address of each function, so the address in a `jal`
  leads to a name.
- A function that both programs have is only named. A function that one of them does not have cannot be
  matched, so its code becomes a part of the claim.
- The arguments are the registers `a0` to `a7` that the code of the called function reads before it writes
  to them. If the file does not have this code, they are all in `mayRead`.
- The results are `a0` and `a1`, each only if the compared function reads it after a call.

## Arm

Armv6-M has the same definitions with other registers. The stack pointer is `r13` and a multiple of 8. `bl`
is a call and puts the return address into `r14`, with the lowest bit set. Arguments are in `r0` to `r3`,
results in `r0` and `r1`, and a function leaves `r4` to `r11` as they were.

## Not covered

- Calls through a register (`jalr` with another register than `ra`), such as those of function pointers, and
  code that calculates addresses with `auipc`.
- A function that comes back to another place than the latest open call, such as `longjmp`.
- Functions that return an address in the stack of their caller, as `memcpy` does.
- Global variables and functions whose addresses the code uses as numbers, when the new build has them at
  other addresses. Memory outside of the stacks is compared at the same address on both sides.
- What only holds for some functions: that a call changes no memory, that its answer is always between 0 and
  10, or that it answers the same when it is called again.
