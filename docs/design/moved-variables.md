# Moved variables

What the answers mean when two builds of a program have a global variable, a constant or a function at another
address in each. The definitions are in [`Matchmark/Trusted/Variables.lean`](../../Matchmark/Trusted/Variables.lean),
next to those for [calls](calls.md), which they extend. A [claim file](../claim-file.md#variables-that-moved) can
say what moved, and `matchmark show` prints it. The judge does not know these definitions, so `matchmark` gives no
verdict with them: `matchmark compare` answers `unknown`. The definitions say what such a verdict has to mean. Hand
proofs in [`Tests/Variables.lean`](../../Tests/Variables.lean) show them on small examples, and
[a search](#the-search-for-differences) finds differences.

The two versions of the code are called the left and the right side.


## The claim

A claim of [`Calls.lean`](../../Matchmark/Trusted/Calls.lean) gets three more fields:

| Field | Meaning |
|---|---|
| `variables` | Each variable, constant or function that both programs have at their own address |
| `addressArgs` of the function | Registers among its arguments, and those that it may read, that hold an address at the call |
| `addressResults` of the function | Registers among its results that hold an address at the return |
| `gp` | The value of `gp` on the left and on the right. Without it `gp` has the same value on both sides |

Each entry of `variables` has these fields:

| Field of `Variable` | Meaning |
|---|---|
| `name` | The same on both sides |
| `left`, `right` | The address of its first byte on each side |
| `size` | The number of its bytes, the same on both sides |
| `kind` | `data`, which the code may read and write; `constant`, which the code may only read and no function changes; or `code`, such as a function, of which only the address counts |
| `addresses` | Where the 4-byte words that hold an address begin, counted in bytes from the start of the variable |

The functions that are only named get the fields `addressArgs` and `addressResults`, too.

## Places and values

Byte `n` of a variable on the left and byte `n` of the same variable on the right are one byte. A byte outside of both
stacks and of all variables is one byte at one address on both sides, as for calls.

Two addresses are the same (`SameAddress`) if they are the addresses of the same byte of a variable, or if they are
the same number and lie in no variable on either side. This is strict: an address one byte behind the end of a
variable is not the address of a byte of it. An address in a stack is the same only if it is the same number on both
sides. Since `equivalent` holds for every two places of the stacks, an address in the function's own stack is not.

A value in a register, or in a word in memory, is one of two kinds, and the claim says which:

- **A number** counts as the same if it is equal on both sides.
- **An address** counts as the same if it is the address of the same byte on both sides (`SameAddress`).

A register at the call is a number unless the function names it in `addressArgs`. At the return, a result is a number
unless the function names it in `addressResults`. A register that the function keeps and that is no result is compared
as it was at the call: as an address if it is in `addressArgs`, as a number if not. Words in a variable are numbers
unless the variable names them in `addresses`. All other bytes are compared one by one: byte `n` of a variable on the
left with byte `n` on the right, and bytes outside at the same address on both sides.

The code may read and write the bytes of each variable of the kind `data`, and read those of each `constant`, at the
address of its own side. On each side no two variables share a byte, and no variable has a byte in the stack
(`Claim.Apart`). Code is not memory that the code may use: a function only counts by its address.

## The answers

**`equivalent`** is defined as for calls: wherever the two stacks are, for every two states at the start that a caller
cannot tell apart, and for everything that the named functions can answer, both sides make the same calls and return
with answers that a caller cannot tell apart. "Cannot tell apart" now means the same values in the sense above: equal
numbers, addresses of the same byte, and the same bytes at the places that are one byte. Two parts of memory that
overlap on one side overlap in the same way on the other. That also holds for a variable and a buffer that a caller
gives the function. No called function changes a constant.

**`different`** starts both sides on the same stack, with the same registers and memory except for what moved: the
bytes of the variables, `gp`, and registers that hold an address, which hold the address of the same byte. Then

- one side calls a function, and the other side calls another one or returns, or
- both call the same function with another value in an argument or a byte that it reads, or
- both return with another value in a result, a register that a function keeps, or a byte that counts.

The claim can mark words that hold an address only inside of variables. A byte in a part of memory or outside of the
variables therefore does not count for `different` if it lies in a 4-byte word, at any of its four offsets, whose two
values are unequal and near (`UnmarkedAddress`): such a word may hold the address of the same byte. A claim in which
only such a word differs gets `unknown`. Marking these words in a part of memory is
[a task of its own](../../tasks/addresses-in-parts.md).

Two numbers differ if they are not equal. Two addresses differ only if they are not *near*: not equal and not at the
same place in the same variable or just behind its end. This is looser than "the same byte", so a value is never the
same and different at once, and no claim is both `equivalent` and `different`.
[`Matchmark/Prove/Variables.lean`](../../Matchmark/Prove/Variables.lean) proves this as
`Claim.not_different_of_equivalent`.

An address just behind the end of a variable is near, but not the same byte. A claim in which a function returns such
an address is not `equivalent`, because a caller that reads through it finds the byte that comes next, which is
another one on each side. It is not `different` either, because a caller that only compares it with the end of the
variable cannot tell the sides apart. The answer is `unknown`.

## Why a relation and not a mapping

Three ways were compared.

- **One memory, with an address mapping for each side.** Each side reads and writes one shared memory through a map
  that sends its own addresses of a variable to the variable's place in the shared memory. Values that are addresses
  have to be mapped, too, so the definition still has to know which values are addresses. It then has the same
  fields as the relation below, and adds a third memory and two maps that a reader has to keep in mind. The two
  stacks, which [calls](calls.md) keeps in two memories, would also have to fit into the shared one.
- **Rename every word that equals an address.** A number that happens to equal the address of a variable on one side,
  such as a counter with the value `0x9000`, would become an address and be compared as one. The same code at the
  same place could then be `different`, and two programs that return different numbers could be `equivalent`. This
  calls things equal that a caller can tell apart.
- **A relation between the two memories,** with types for the values that hold addresses. This is the one chosen. It
  is the same form as the definitions for calls: two states, and a list of what must be the same in them. A claim
  without variables, without addresses and without a value for `gp` asks for the same as a claim of `Calls.lean`.

The types make the claim say what it means. A caller that gets a number in `a0` can print it, so a moved address in
`a0` is a difference. A caller that gets an address can only follow it, so the same address of the moved variable is
no difference. Without the types one of the two cases gets the wrong answer.

## Questions that the definitions answer

Each question is a small piece of C with the machine code of one side. The linker puts `x` at `0x9000` on the left
and at `0xa000` on the right, and `y` the other way round.

| Question | C | Left side |
|---|---|---|
| The address of a variable in a register at the end | `return &x;` | `lui a0, 0x9; ret` |
| The address stored to memory | `p = &x;` | `lui a5, 0x9; sw a5, %lo(p)(…)` |
| The address compared with zero | `return &x != 0;` | `lui a0, 0x9; snez a0, a0` |
| The address compared with another one | `return q == &x;` | `lui a5, 0x9; sub a0, a0, a5; seqz a0, a0` |
| Two addresses subtracted | `return (char *)&y - (char *)&x;` | `li a0, 0x1000` |
| An address one byte behind the end | `return &x + 1;` and `return *(&x + 1);` | `lui a0, 0x9; addi a0, a0, 4` |
| An address through a shift | `return (uintptr_t)&x >> 4;` | `li a0, 0x900` |
| A pointer that was in memory at the start | `return *p;`, where `p` points to `x` | `lw a5, %lo(p)(…); lw a0, 0(a5)` |
| A variable of another size on one side | `char buf[16];` and `char buf[32];` | `lui a5, 0x9; lbu a0, 20(a5)` |
| A variable on one side only | `static int cache;` in one build | `lui a5, 0x9; lw a0, 0(a5)` |
| Two variables that changed places | `x = y;` | `lui a5, 0xa; lw a4, 0(a5); lui a5, 0x9; sw a4, 0(a5)` |
| A variable that overlaps a buffer of the caller | `void f(int *q) { *q = 1; x = 2; }`, called as `f(&x)` | `sw t0, 0(a0); lui a5, 0x9; sw t1, 0(a5)` |
| Constant data in both programs | `return digits[i];` with `const char digits[] = "0123456789";` | `lui a5, 0x9; add a5, a5, a0; lbu a0, 0(a5)` |
| A variable found through `gp` | `return x;` | `lw a0, -2000(gp)` |
| The address of a function | `register(handler);` | `lui a0, 0x9; addi a0, a0, 0x120; call register` |

## Answers

[`Tests/Variables.lean`](../../Tests/Variables.lean) proves the answers marked with a link. The others follow from the
definitions in the same way.

| Question | Answer |
|---|---|
| The address of a variable in a register at the end | [`equivalent`](../../Tests/Variables.lean) if the register is in `addressResults`, [`different`](../../Tests/Variables.lean) if not |
| A number in, the address of a variable out | [`equivalent`](../../Tests/Variables.lean) if the result is in `addressResults` |
| `NULL` as an address | [`equivalent`](../../Tests/Variables.lean): address 0 lies in no variable, so it is the same on both sides |
| An address in the function's own stack, returned as an address | [Not `equivalent`](../../Tests/Variables.lean): the stacks are at other places on each side |
| A read through a pointer argument to a variable | [`equivalent`](../../Tests/Variables.lean) if the argument is in `addressArgs` |
| The address of a variable stored into a buffer of the caller | `unknown`: the claim cannot mark the word as an address, and [the byte does not count](../../Tests/Variables.lean) for `different` |
| The address stored to memory | `equivalent` if the word is in `addresses` of the variable, [`different`](../../Tests/Variables.lean) if not |
| The address compared with zero | `equivalent` when the variable is at address 0 on neither side |
| The address compared with another one | `equivalent` if the other one is an argument in `addressArgs`: both point to the same byte, so both comparisons agree |
| Two addresses subtracted | [`different`](../../Tests/Variables.lean) when the distance changed: the result is a number |
| An address one byte behind the end | [Not `equivalent`](../../Tests/Variables.lean), and not `different`: `unknown`. A read through it is [`different`](../../Tests/Variables.lean) when the byte behind is another one on each side |
| An address through a shift | `different`: the result is a number |
| A pointer `p` that was in memory at the start | `equivalent` if the word of `p` is in `addresses`: at the start it points to the same byte on both sides |
| A variable of another size on one side | `unknown`: a variable has one size, so the claim cannot name it, and code may only use memory that the claim names |
| A variable on one side only | `unknown`, for the same reason |
| Two variables that changed places | [`equivalent`](../../Tests/Variables.lean). The same machine code on both sides is [`different`](../../Tests/Variables.lean) |
| A variable that overlaps a buffer of the caller | Decided by the run: the buffer has to overlap the variable in the same way on both sides |
| Constant data in both programs | The kind `constant`: the code reads each side's copy, no function changes it |
| A variable found through `gp` | `gp` has the value of the claim on each side, and the variable is at its place on each side |
| The address of a function | The kind `code`: its addresses count as the same, its bytes are not memory of the code |

A counter that moved and a loop over an array that moved are [`equivalent`](../../Tests/Variables.lean), too: the loop
clears the two words of an array of 8 bytes, and the proof follows both of its rounds.

## Proofs

[`Matchmark/Prove/Variables.lean`](../../Matchmark/Prove/Variables.lean) has what the hand proofs use:

- reads and writes of a variable on both sides keep the memories the same (`SameMemory.read`, `SameMemory.write`),
- a decidable form of `Claim.Apart` for variables and stacks given as numbers (`Claim.apart_of_bounds`),
- each byte has one partner on the other side when the variables lie apart (`Claim.Apart.shape`), also with parts of
  memory that begin at the same address on both sides and lie in no variable (`Claim.Apart.shape_of_parts`),
- `Claim.not_different_of_equivalent`: no claim gets both verdicts.

[`Tests/Variables.lean`](../../Tests/Variables.lean) proves these answers by hand:

| Code | Answer | Theorem |
|---|---|---|
| `x++` with `x` at another address | `equivalent` | `counter_moved` |
| `x = y` where `x` and `y` changed places | `equivalent` | `swapped_places` |
| A loop that clears an array that moved | `equivalent` | `loop_moved` |
| `return &x;`, `a0` an address | `equivalent` | `address_returned` |
| `return &x;`, `a0` a number | `different` | `number_returned` |
| `return &x + 4;`, `a0` an address | Not `equivalent` | `past_end_not_equivalent` |
| The same code for `x = y` on both sides, where `x` and `y` changed places | `different` | `same_code_differs` |
| A read of the byte behind `x`, which is `y` on the left and `z` on the right | `different` | `byte_behind_differs` |
| `return &y - &x;` where they changed places | `different` | `distance_differs` |
| `p = &x;` where `p` holds a number for the claim | `different` | `stored_address_differs` |
| `x++` | Not `different` | `counter_not_different` |
| `return *p;` with `p` an address to a moved `x`, the result a number | `equivalent` | `read_through_moved` |
| `return &x;` from a function that gets a number | `equivalent` | `number_in_address_out` |
| `return NULL;`, `a0` an address | `equivalent` | `null_returned` |
| `return frame;` with `frame` in the function's own stack, `a0` an address | Not `equivalent` | `frame_not_equivalent` |
| `*q = &x;` with `q` a buffer of the caller | The byte does not count for `different` | `stored_in_buffer` |

## The search for differences

[`Matchmark/Prove/CallDifferent.lean`](../../Matchmark/Prove/CallDifferent.lean) looks for a difference with trial
runs, as for [calls](calls.md). An example has the numbers of the left side only. The right side follows from it:
each variable has the same bytes at its own address, and a register or word that holds an address gets the address of
the same byte. The search tries zero and addresses at the start and at the end of each variable for these.

A run can show a difference that does not count: two addresses just behind the end of a variable, the bytes of an
address in a buffer of the caller, or an address in the stack. The search keeps such a difference apart and says why
it does not count.

[`Matchmark/Prove/VariableCheck.lean`](../../Matchmark/Prove/VariableCheck.lean) has the check for an example. If it
holds, the claim is `different` (`different_of_check`). The proof that the search writes has Lean evaluate the check.
Lean looks at every byte of every variable at the start, at each call and after it, so the time of the proof grows with
the size of the variables: a table of 4 KB takes seconds, one of 64 KB a minute or more.
[`Tests/VariableDifferent.lean`](../../Tests/VariableDifferent.lean) has the pairs of the table of answers with what the
search finds for each.

## Not covered

- `auipc`. Position-independent code and the medium code model get the address of a variable from the address of the
  instruction. The processor model does not cover `auipc`, so such code gets no verdict.
- A variable of another size on each side, or on one side only.
- A value of which only some bits are an address, such as a pointer with a tag in its low bits, or an address that is
  stored in two halves.
- A word that holds an address in memory outside of the variables, such as in a buffer of the caller or in the stack.
  Where its two values are near, its bytes do not count for `different`, and the answer is `unknown`.
- Calls in which an argument, a word marked as an address, or the answer of a named function is an address just behind
  the end of a variable, such as an `end` pointer. Such an address is not the address of a byte of the variable.
- Two entries of `calls` with the same `Calls.Function` part: the definitions read both as the first one. A claim file
  cannot have them, because it refuses two named functions with one name.
- Addresses in the stack: they are numbers, as for [calls](calls.md).
- That a claim without variables asks for the same as the claim of `Calls.lean` holds by the definitions, but it is
  not proved.
