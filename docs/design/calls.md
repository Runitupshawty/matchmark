# Calls

What the answers mean for a function that calls others ([milestone 5](../roadmap.md#5-everyday-use)). The definitions
are in [`Matchmark/Trusted/Calls.lean`](../../Matchmark/Trusted/Calls.lean), next to [the
statement](../../Matchmark/Trusted/Claim.lean) for code without calls. [Claim
files](../claim-file.md#claims-with-calls) hold such claims. The search finds and proves differences, as
[below](#how-the-search-finds-a-difference) says, and [proves that there are none](#how-a-proof-goes). The judge
decides a proof made elsewhere too: it writes the claim as Lean source next to the statement, and a
[certificate](../certificate.md) with such a claim goes through `matchmark recheck` like any other. The judge builds
`Calls.lean` only for a claim with calls.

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

The table is about a part in a stack. A part outside of both stacks is memory outside of the stacks: it has
the same bytes on both sides at each call, `fill` or not, and a call can change it to the same unknown bytes,
also with the use `read` or `scratch`. A part whose register is `sp` is in the stack. A part behind another
register can be anywhere, so a called function that does not get it can still change it, in the case that it
is outside of the stack.

Bytes that no code gives a value, such as the padding in a `struct`, are left out by naming the parts around
them.

## Two stacks

The two sides keep different numbers in their stack frames, so a local variable has another address on each
side. Each side therefore has a stack of its own, a range of addresses, and `equivalent` holds for every
place of the two ranges. An address in the stack is therefore another number on each side. It
can never pass for the same argument, for the same result or for the same number in memory outside of the
stacks.

If the address of a local variable is an argument, the claim names the bytes behind it in `memory`, and
leaves the register out of `args`. This says that the function uses the address only to get to these bytes.

At the start and at each call (`Function.Ready`):

- the stack pointer is a multiple of 16,
- it is inside of the stack, with at least `stack` bytes below it,
- no byte of a named part is in the stack below it,
- every byte of a part whose register is `sp`, such as an argument on the stack, is in the stack,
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

- `sp`, `gp`, `tp` and `s0` to `s11` are as before, except for those in `results`. So is the stack from the
  stack pointer on, except for the parts that the function may write to.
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

Only calls that meet the conditions at a call, and returns to a multiple of four, count here. The registers
that count are those in `results` and those that a function has to leave as they were. The bytes that count are
those outside of the stack and in the named parts, except for those that only `scratch` parts have. A claim
names at most one function at each address of a side. The definitions do not check this: a run takes the first
name, and another name at the same address is never called. The reader of claim files refuses such a file.

The answers of the named functions are a part of what is shown, as in "if `g` returns 5". Both sides get the
same from each call, also in registers and bytes that do not count.

**`unknown`** is the answer for a difference that perhaps does not count, such as one in a `mayRead` register
or in memory that the description of the called function does not name. The reason names the call and the
place. An address in the stack is a number like any other where the description says that it counts: in a
register of `args` or `results`, in a part that is read, or in memory outside of the stacks when the function
returns. Two builds with stack frames of other sizes then differ.

[`Matchmark/Prove/Calls.lean`](../../Matchmark/Prove/Calls.lean) proves that no claim gets both verdicts,
and that the same code, at the same addresses on both sides, is never `different`.

## What the answer takes for granted

The description of the compared function says what counts. A register in which the code returns something and
that `results` does not name is not compared.

The description of each function that is only named is a condition of the answer, and the answer lists it for
each of them. For the same arguments, memory and earlier calls, on both sides, a function `g`

- returns, with the same values in `results`, in the named parts and in memory outside of the stacks,
- leaves the registers and the stack of its caller as described above,
- depends on nothing else, such as other registers, or an address in the stack that it gets,
- writes every byte of a `fill` part, and needs at most `stack` bytes of stack,
- does not keep an address in the stack of its caller to use it in a later call.

The theorem `Claim.Equivalent.meets` says what follows. If every named function returns and meets its
description on both sides, then the compared function meets its own when they all run together. So an
`equivalent` for `g` shows that `g` meets its description, if the functions that it names return and meet
theirs. If `g` names a function that never returns, such as `abort`, `g` perhaps does not return either, and
the answer does not say when. The answer also does not check `returns` of the compared function.

## Examples

[`Tests/CallPairs.lean`](../../Tests/CallPairs.lean) has the machine code of the first two pairs and proves their
answers; [`Tests/JudgeCalls.lean`](../../Tests/JudgeCalls.lean) has the judge accept both proofs.
[`Tests/Calls.lean`](../../Tests/Calls.lean) proves the others. `matchmark compare` answers `different` for each pair
with that answer, `equivalent` for the first one, and `unknown` for the last one
([`Tests/CallDifferent.lean`](../../Tests/CallDifferent.lean) and
[`Tests/CallEquivalent.lean`](../../Tests/CallEquivalent.lean)). From a compiler are the examples
[`call-too-many`](../../examples/call-too-many/) and [`read-before-call`](../../examples/read-before-call/), which are
`different`, and [`calls-optimization-levels`](../../examples/calls-optimization-levels/),
[`call-as-a-jump`](../../examples/call-as-a-jump/) and [`calls-with-memory`](../../examples/calls-with-memory/), which
are `equivalent`. [`calls-in-a-loop`](../../examples/calls-in-a-loop/) asks a function up to ten times until it answers
something else than 0, and in [`calls-in-a-loop-wrong`](../../examples/calls-in-a-loop-wrong/) one side asks only nine
times.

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

## How the search finds a difference

[`Matchmark/Prove/CallDifferent.lean`](../../Matchmark/Prove/CallDifferent.lean) makes up inputs and answers, and
[`Matchmark/Prove/CallRuns.lean`](../../Matchmark/Prove/CallRuns.lean) runs both sides with them:

- The first trial has all registers and memory 0, and each named function answers 0. The others take numbers from 0,
  1, 2, `0x7fffffff`, `0x80000000`, `0xffffffff`, `0xff`, `0x80`, `0xffff`, `0x8000`, and the constants of the code and
  their neighbours. A `lui` followed by an `addi` on the same register gives one constant, their sum. In most trials,
  most numbers are 0.
- The stack pointer is a multiple of 16 with room below it for the compared function and the deepest called one. The
  stack goes from there up past the parts that the compared function gets on the stack.
- The first call of each side gets the same answer, and so does the second, and so on: the registers, the bytes
  outside of the stack, and the bytes of the parts that the function writes, by their place in the part.

A difference counts only if [`Matchmark/Prove/CallCheck.lean`](../../Matchmark/Prove/CallCheck.lean) agrees: it checks
the conditions at each call, that each call cannot tell the sides apart before the difference, that each answer fits
the description, and the difference itself, and it is the same check that the proof evaluates. The search then leaves
out each number of the input and of the answers that is not needed for the difference, and the proof is
`different_of_check` with the simplest example and `decide +kernel`. The answer shows the input, what each call answers,
and where the sides differ. These lines come from the search; the judge checks the proof, which holds the same
numbers:

```text
different
With ra = 0x00000100, sp = 0x00007f00, all other registers 0, all memory 0, and the stack from 0x00007ec0 up to 0x00007f00:
  Call 1, of g, answers zeros.
  At call 2 the left side returns and the right side calls g.
```

The trial runs start only with registers that meet the `assume` of the compared function. If they only differ in a way
that perhaps does not count, the answer is `unknown`, and the reason names the call and the register or the byte, and
says why it does not count:

- `g` perhaps reads the register (`mayRead`), or the byte is not in a part that `g` reads.
- A description does not cover a call: the reason names the call and what fails, such as `sp` not a multiple of 16 or
  a condition of `assume`.
- The difference shows up only with the two stacks at different places. Then a register or a byte holds an address in
  the stack. An address in `arguments` is better left out, with the memory at it named in `memory`.

Two sides that call the same functions in another order always differ.

## How a proof goes

[`Matchmark/Prove/CallEquivalent.lean`](../../Matchmark/Prove/CallEquivalent.lean) turns the whole claim into one
problem for the SAT solver, in the way of [other proofs](../how-it-works.md#proofs-from-a-sat-solver): each 32-bit
number is a row, and the solver has to find a contradiction in the clauses and in "one of these pairs of rows differs".

- **Rows at the start.** A register that both sides have in common (`args`, `mayRead`, `gp`, `tp`) is one row for both.
  Every other register, the stack pointer and the return address among them, is one row for each side. So the solver
  knows nothing about how far the two stacks are apart.
- **Memory.** A byte has the name of a register and its distance from what this register held at the start: the stack
  pointer for the stack frame, another register for a part that the caller gives. A load or store has to be at such an
  address, which the sums of rows show and which is never a matter of the solver. Each side has a list of the bytes
  whose rows are known. A store puts its bytes there, and what the list has for other bytes that it perhaps
  changed is forgotten: those behind another register, unless a condition `apart` says that the store is not there or one
  of the two is in the stack frame.
- **Memory that both sides have in common.** At the start these are the parts of the compared function, other than
  `fill` parts. A byte in them that no side has stored to gets one new row for both sides at the first load. A load
  from a byte that nothing is known about makes a new row for this side.
- **At a call.** Both sides call the same function, both stack pointers are known to be a multiple of 16 with enough
  room, and the pairs of rows that have to be the same are goals: `args`, `mayRead`, `gp` and `tp`. Each condition of
  the called function (`assume`) becomes a goal for each side: a calculation with the register gives a row that has to
  be the row of a constant. A condition `apart` is no goal: on each side the two parts have to be in the frame or in
  parts of the compared function, and their places have to show that they share no byte. They do if both are in the
  frame or behind one register, and do not overlap there, if only one of the two is in the frame, or if a condition of
  the compared function says it. Each part of the called function is in the frame on both sides, or at one place in the
  parts of the compared function. Two of its parts share the same bytes on both sides, or are known to share none. The
  bytes of each part that is not `fill` are goals, and so is each byte behind another register than `sp` that a side
  has stored to.
- **After a call.** A register in `results` is one new row for both sides. Every other register that the call may
  change is one new row for each side. The other registers keep their rows, and so do the bytes at and above the stack
  pointer that are not in a `write`, `fill` or `scratch` part. Both sides have the bytes of the parts in common,
  except for `scratch` parts. All other bytes are forgotten.
- **At a branch.** If the rows do not say where a branch goes, the proof follows both ways, one after the other, each to
  the end of both sides. So a loop is followed round by round. A way has a guard: a literal that is true in the runs
  that take it. A goal on a way only has to hold if the guard is true. For a way that no run takes, the solver shows
  that the guard is false, and the proof does not follow it.
- **At the end.** The goals are the results, the bytes of the parts of the compared function that are not `scratch`, and
  for each side that the registers that it has to leave, the stack pointer and the return address are what they were at
  the start.

`walk` in [`Sat/CallWalk.lean`](../../Matchmark/Prove/Sat/CallWalk.lean) does all this, and `walk_shows` says once and
for all that it is right. A proof for a claim applies `equivalent_of_calls` from
[`Sat/CallProblem.lean`](../../Matchmark/Prove/Sat/CallProblem.lean): the kernel follows the code itself, and the
certificate brings an input that meets the conditions, how far to follow the code, which ways no run takes, and the steps
of the solver.

Trial runs tell which ways to follow: those that one of them takes. If the solver finds an input that takes another
way, trial runs with this input join the others, and the search begins again. A proof follows at most 1000 calls on a
way and 2000 ways, and a way passes the same branch at most 128 times.

If the solver finds values for which a pair of rows differs, the search runs both sides with these values as
registers, memory and answers. A difference that counts is the answer `different`. Otherwise the answer is `unknown`,
and the reason names the first pair that differs: the call, or the end, and the register, the bytes or the condition.
If a side cannot be followed, the reason names the instruction.

These get no proof:

- a loop whose rounds nothing limits, because their number depends on the input or on what a called function answers.
  The reason names the branch in the loop,
- a load or store at an address that comes from memory of the caller or from a called function,
- a call of a function with a condition `apart` about two pointers of the caller, unless the compared function has a
  condition that says so. The reason names the condition,
- a call of a function whose description does not name all memory that the compared function gets, other than `scratch`
  parts and parts at `sp`. The definitions leave open whether this memory is in the stack of only one side, where a call
  cannot change it. So `g(); return *p;` is not `equivalent` to itself unless the description of `g` names `*p`.

## How a claim names a function

A [claim file of format 3](../claim-file.md#claims-with-calls) gives each side its pieces of code with their
addresses, and the compared function and each function that is only named an entry of the same kind:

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

[`matchmark claim`](../claim-file.md#functions-with-calls) fills such a file from two compiled programs (ELF files):

- The symbol table of a program has the name and the address of each function, so the address in a `jal`
  leads to a name.
- A function that both programs have is only named. A function that one of them does not have cannot be
  matched, so its code becomes a part of the claim.
- The arguments are the registers `a0` to `a7` that the code of the called function reads before it writes
  to them. Those that it reads in one program only are in `mayRead`, and all of them if a program does not have this
  code.
- An argument that is an address in the stack of the caller is in `mayRead` too. The two stacks can be at different
  places, so two sides that do the same can pass different addresses.
- The results are `a0` and `a1`, each only if the compared function reads it after a call, or returns it.
- The stack that a function needs is the longest chain of frames from it down. For code that does not tell, it is 4096
  bytes.

## Arm

The definitions are for RV32 only. For Armv6-M they need other registers: the stack pointer is `r13` and a
multiple of 8, `bl` is a call and puts the return address into `r14`, with the lowest bit set, arguments are in
`r0` to `r3`, results in `r0` and `r1`, and a function leaves `r4` to `r11` as they were.

## Not covered

- Calls and jumps through a register (every `jalr` but `ret`), such as those of function pointers, and
  code that calculates addresses with `auipc`.
- A called function that gets other parts of memory at each call: a buffer whose size is an argument, a
  variable number of arguments on the stack, or memory that it finds through a pointer in memory.
- A called function that keeps an address in the stack and reads or writes there in a later call.
- A copy that belongs to the called function alone and is behind a pointer, such as a large `struct` passed by
  value. A `scratch` part says that its bytes do not count at the end, not that it is in the stack.
- A register of which only some bits count, such as one that carries a small `struct` with padding. A
  register in `args` or `results` counts as a whole, so a difference in the other bits is one for Matchmark.
- A function that comes back to another place than the latest open call, such as `longjmp`.
- Functions that return an address in the stack of their caller, as `memcpy` does.
- Global variables and functions that the new build has at other addresses. Memory outside of the stacks is
  compared at the same address on both sides. [Moved variables](moved-variables.md) has the definitions for them.
- What only holds for some functions: that a call changes no memory, that its answer is always between 0 and
  10, or that it answers the same when it is called again.
