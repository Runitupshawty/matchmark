# Branches, memory and loops

The design for whole functions, which decide, read and write memory, and repeat ([milestone
3](../roadmap.md#3-whole-functions)). A change to `Matchmark/Trusted/` needs a [second
reading](../../AGENTS.md#reading-trusted-code).

## What the answers mean

`equivalent` means: for every input that counts, both pieces of code return, and with the same results. A run that
goes on forever, leaves its own instructions or does something the model does not cover never returns. If an input
that counts leads to such a run, there is no `equivalent`, and that input cannot show `different`.

## What a run is

A run is a chain of steps from one instruction to another. An instruction is named by its place in the
list: 0, 1, 2 and so on. The [model](../../Matchmark/Trusted/RV32.lean) holds the registers and memory
together in the state. In short, its definitions are these:

```lean
/-- Where one step leads. -/
inductive Next
  | at (index : Nat) (s : State)
  | exit (e : Exit)

/-- One instruction. `none` means that the model does not cover what happens. -/
def step (code : List Word) (index : Nat) (s : State) : Option Next

/-- From instruction `index` in state `s` the code gets to a `ret` and ends with `e`. -/
inductive Returns (code : List Word) (e : Exit) : Nat → State → Prop
  | ret {index : Nat} {s : State} (h : step code index s = some (.exit e)) :
      Returns code e index s
  | step {index : Nat} {s : State} {index' : Nat} {s' : State}
      (h : step code index s = some (.at index' s')) (rest : Returns code e index' s') :
      Returns code e index s
```

In the model, `code` is a list of instructions of 32 or 16 bits, and `step` and `Returns` also take the parts
of memory that the code may use.

`Claim.Equivalent` and `Claim.Different` say `Returns c.left a 0 s` for "started in the state `s`, the
left code ends with `a`". They exclude each other because a run has at most one result.

There is no limit on the number of steps in these definitions. The limit is a matter of the search:
`runFor n` runs at most `n` steps, and if it ends, the code `Returns`.

- **Branches and jumps** (`beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu` and `jal x0`) lead to the byte that is
  `offset` bytes from their own first byte. If that is not the start of an instruction of the same list, the
  step is not covered. [A place in the code](README.md#places-in-the-code) counts instructions, not bytes.
- **Several `ret`s** are fine, and so is code that is never reached.
- **Calls** (`jal` and `jalr` that keep a return address) and `auipc` are not covered. They need to know at which
  address the code is. Code with calls has [definitions of its own](calls.md).

## Memory

Memory gives a byte for each address. Numbers of two and four bytes are stored with the lowest byte
first. Addresses go around at 2^32, as the RISC-V manual says.

The claim names the parts of memory that the code may use, in the
[statement](../../Matchmark/Trusted/Claim.lean) and in format 2 claim files.

The search for proofs follows loads and stores at a register's first value plus a constant
([below](#proofs-for-code-with-memory)). The search for differences follows all of them, and tries
[other contents of memory](../how-it-works.md#differences-in-memory). All inputs that the searches use meet the
conditions of the claim, also those about addresses. A proof uses `apart` only to tell
[which cells are separate](#two-cells-that-may-be-the-same).

In a claim file:

```json
"memory": [
  {"name": "text",  "at": "a0", "bytes": 64, "access": "read"},
  {"name": "sum",   "at": "a1", "bytes": 4,  "access": "write"},
  {"name": "stack", "at": "sp", "offset": -32, "bytes": 32, "access": "scratch"}
]
```

- `at` is a register, and what it holds *when the code is entered* counts. `offset` is added to it. With
  `x0` the part has a fixed address.
- `read` parts may only be read. `write` and `scratch` parts may be read and written.
- At the end each byte is compared, also those outside of all parts. Only a byte that is in a `scratch`
  part, and in no part of another kind, may be different.
- An access has to lie in one part with all its bytes. An access outside of all parts, a write to a `read`
  part and an address that is not a multiple of the size are not covered. So a claim cannot get a verdict
  by leaving out memory that the code uses. In a part of 2^32 bytes or more, an access crossing the part's
  first address can also be refused; this gives `unknown`, not a wrong verdict.
- Parts may overlap. If the code relies on two parts being separate, the claim has to say so with a
  condition: `{"apart": ["text", "sum"]}`.
- A pointer to four-byte numbers needs a condition too: `{"register": "a0", "multipleOf": 4}`.

A verdict on a claim that names memory says what is left out: memory is plain memory (no devices, no other threads,
no interrupts), and the code does not change itself. Memory that a device or an interrupt handler can change is not
covered. Marking it as `shared` is [planned](README.md#events).

## Proofs for code with branches

The code is in [`Place.lean`](../../Matchmark/Prove/Sat/Place.lean),
[`Paths.lean`](../../Matchmark/Prove/Sat/Paths.lean) and
[`Check.lean`](../../Matchmark/Prove/Sat/Check.lean). The way through the
[SAT solver](../how-it-works.md#proofs-from-a-sat-solver) is the same as for code that only calculates.
For such code the search follows one state: which row each register is in. With branches there are several
*open places*:

```lean
structure Place where
  index : Nat          -- the next instruction
  guard : Lit          -- a bit that is one if the run gets here
  row : Nat → Nat      -- which row holds each register, if it does
```

In the code, `row` has the type `Rows`, a table of these numbers. The 32 registers come first, and then the
[cells of memory](#proofs-for-code-with-memory).

The search and the check go through the code in the same way: take the open place whose turn it is, and do
one instruction there. Usually that is the place with the smallest index.

- **An instruction that calculates** adds its rows, as in code without branches. If the run does not get
  here, these rows hold numbers that mean nothing. That does no harm, because the clauses about them remain
  true.
- **A branch** makes two places out of one. Their guards say "gets here and the condition holds" and
  "gets here and it does not".
- **Two open places with the same index** become one. The new guard is "one or the other", and each
  register that is in different rows gets a new row: the first value if the first guard is one, else
  the second. If the two places parted at one branch, the new guard is the one from before the branch, and
  the condition of the branch chooses between the rows.
- **A `ret`** is a place too, behind the last instruction. So in the end each side has one result.

Two facts stay true after each step, for every input that counts: *if a guard is one, then the run
gets to this place, and the registers hold what the rows say*, and *one of the guards is one*. In the
end the clauses say "a place is still open, or the results differ", and the solver shows that this is
impossible.

Taking the smallest index first joins the two ways of an `if` before going on. It also unrolls a
loop, round by round. But as long as the loop may go on, its start has the smallest index, and the code
behind the loop never gets its turn. So after the last round this place is *given up*: it stays open, but
nothing is done there any more. The solver shows that no run is there. If the number of rounds is the same
for every input, the solver is not even asked. The search knows the counter in each round, so it follows the
branch at the end of the loop one way only, and the loop gets the rows that the same code has without a loop.

Some code needs another order. A loop can go back to its start from several places: with a `continue`, or
because the compiler has put a part of an `if` behind the end of the loop. In the order of the indices, the
first way that is back at the start would be a round ahead of the others. Where they meet, a counter or an
address would have two values, and the search would no longer know it. And if a part of an `if` is behind the
`ret`, the code that both ways lead to would be followed twice.

For such code the plan of a side has a list of *turns*, a number for each instruction, and the open place with
the smallest number is next. [`Turns.lean`](../../Matchmark/Prove/Sat/Turns.lean) makes the list from the
branches and jumps. It is a [weak topological order](https://doi.org/10.1007/BFb0039704): an instruction comes
before those that it leads to, and a loop is in one piece, with its start at the end. So all ways through a
round meet at the start before the next round begins, and the code behind the loop comes after the last round.
A proof is right with any list. Nothing has to be proved about this one, and the list is only there if the
order of the indices will not do.

Two ways can also meet with different addresses. In a loop over a string in which a backslash takes the next
character along, some rounds go on by one byte and others by two. If two such places became one, the pointer would
get a new row, and it would not be known which bytes the next round reads. So the plan can name parts of the code in
which places *stay apart*, each part from one turn to another, and for each a register or a cell of memory. Places in
which it holds different numbers stay two there, each with an address that is known. The one with the smaller number
goes first, or the one with the larger number if the numbers get smaller from round to round. So the others wait for
it, and rounds that have come equally far still become one place. At the start of the loop there are then at most as
many places as the pointer has values.

[`Apart.lean`](../../Matchmark/Prove/Sat/Apart.lean) finds these parts. When a test run needs an address that is not
known, it goes back to the first meeting of two ways on which the number was known. The places stay apart from there
to the instruction that needs the address, or in the whole loop if the way there leads through its start, and the
search follows this side again. A proof is right with any list of such parts too.

A pointer can also go on by a number calculated without a branch, as in `p += (c == '\\')`. Then it has several
values on one and the same way. So one place can also become two behind an instruction that calculates, as at a branch
that asks whether the result is zero: in one of them the register holds 0, and in the other one 1. That is right behind
an instruction whose result is always 0 or 1. These are `slt`, `sltu`, `slti`, `sltiu`, an `andi` with 1 and an `srli`
by 31. If the result is known, there is only one place.

The plan names the instructions where this happens. If an address is not known, and that is not because two ways have
met, `Apart.lean` goes back to the first such instruction that the address depends on. The two places stay apart from
there to the instruction that needs the address, or until the number is part of another one in another register, such
as the pointer. Each such instruction makes up to twice as many places, until they meet again. A number with more than
two values, as from a table, does not get places of its own.

## Proofs for code with memory

The code is in [`Memory.lean`](../../Matchmark/Prove/Sat/Memory.lean) and in the files named above. The way
through the solver is the same as above. What an open place knows about the registers it also knows about
memory, in pieces of four bytes, or of one:

```lean
/-- Four bytes of memory, or one. The address is what a register holds at the start, plus a constant. -/
structure Cell where
  reg : Reg
  offset : Word
  /-- four bytes, and not one -/
  word : Bool
```

The search names the cells that the code uses, one list for both sides, such as `sp - 4` and `sp - 8`. It finds
them by going through the code: when it comes to an address without a cell, it adds one.
A place then has a row for each register and one for each cell. At the start the row of a cell is a new
one that nothing is known about, because memory may hold anything. After that:

- **`lw` from a cell** of four bytes gives the register the row that the cell has now.
- **`sw` to a cell** of four bytes gives the cell the row that the register has.
- **Two places that become one** choose between the rows of a cell as they do for a register.

Loads and stores of whole words need no clauses of their own for this. A register that is saved on the stack and
loaded again is in the same row as before, and the solver never hears of it.

What stays true after each step, for every input that counts: if the guard of a place is one, then the run
gets to this place with registers and cells that hold what their rows say, and *every byte outside of all
cells is what it was at the start*. A list that lacks a cell, or names too many, can only make the check
fail.

### Bytes and halfwords

Where one of the two sides loads or stores less than a word, each byte is a cell. Its row is a number below 256
([`Bytes.lean`](../../Matchmark/Prove/Sat/Bytes.lean)).

- **A load of several bytes** needs a row for the number that they are together. This number is a sum: the first
  byte, 256 times the second one, and so on. So it is found again like other
  [sums](#which-cell-an-address-is), and code that puts the same bytes together with shifts and additions
  gets the same row. A new row has clauses that say which bit of which byte each of its bits is.
- **A store** needs a row for each byte of the number. The check remembers which byte of which number a row is.
  A load of all four bytes of a number gives the row of the number.
- **`lb` and `lh`** make a number with a sign, like a shift to the left and one back (`slli`, `srai`), and get
  the same rows as these.

While the search for cells goes through the code, it notes which bytes are used on their own. If one of them is
in a cell of four bytes, the search begins again and takes four cells there.

### Which cell an address is

Most addresses are a register at the start plus a constant, but it can take several instructions to get
there: the stack pointer goes down by 32 and up again, and a pointer moves on by 4 in each round of a loop.
So the check remembers of each sum which rows it adds up, how many times each of them, and with which
constant ([`Total.lean`](../../Matchmark/Prove/Sat/Total.lean)). None of these rows is a sum itself. All of
this is one number, the *total*, with 64 bits for the constant and 64 bits for each row. So equal sums have
equal totals:

- A sum that was made before is not made again. `(sp - 32) + 32` is the row of `sp`, without clauses, and
  `(a + b) + c` is the row of `(c + a) + b`.
- Two rows whose totals only differ in the constant are equal exactly if the constants are. A loop that runs
  until a pointer has reached `a0 + 40` is followed without the solver.

That helps code without memory as well. If the total of an address has a single row, and that once, then
this row and the constant say which cell a load or a store uses. A number that is the same in every run has a
total without rows. It is an address too, with the register `x0`. The same goes for a register whose value is
a condition of the claim. So one address has one name.

### Which accesses are allowed

The model has no step for an access that is not allowed, and code that gets there never returns. So
the check has to know of every load and store that it is allowed. It calculates that from the claim, without
the solver:

- The address of a word is a multiple of four if the constant is, and if a condition says so about the
  register. The address of a halfword has to be a multiple of two, and a single byte needs no condition.
- All bytes are inside a part that starts from the same register, by their constants. For a store this must not
  be a `read` part.

If it does not know, the place goes where a place is given up. The solver then has to show that no run
is there.

### Two cells that may be the same

A store to one cell must not change another. For cells of the same register the constants decide that. Two
different registers may hold the same address. Their cells are separate only if a condition of the claim
keeps two parts `apart` and each of the cells is inside one of them. A proof follows a store only to a cell
that is separate from all others. Loads do not need that. As long as nobody writes, two cells may be the
same bytes.

The check does not go through all pairs of cells, because a loop over two buffers can have thousands of
them. It writes a set of cells as one number with a bit for each cell, and makes such a number for every
register and for both parts of every condition. For a cell that the code stores to, it joins the sets that
are separate from it, and the result has to be the set of all others.

### The end

Both sides start with the same memory and change nothing outside of the cells. So only cells are compared. A
cell is left out if it is inside a `scratch` part and outside of every part of another kind. The constants
decide that if the parts have the same register. With a stack and a buffer at two registers, it takes the
condition that they are apart.

### Calculated addresses

An address that depends on the input, as in a table lookup, can be that of any number in a part of memory. The plan
of a proof names a *table* for each such load and store: the index of the instruction, the register and constant where
the table starts, and how many numbers it has. The check calculates from the claim that each of them may be
loaded or stored. The solver has to show that the address is one of theirs
([`Lookup.lean`](../../Matchmark/Prove/Sat/Lookup.lean)).

- The *distance* is a row with the address minus the start of the table. There is a literal that is true if the
  distance is smaller than the table and a multiple of the size of one number.
- If this literal is false, the place goes where a place is given up, as with an access that is not allowed.
- A load chooses with the bits of the distance, from the highest to the lowest. For `n` numbers these are `n - 1`
  choices. One comparison of the address for each number would take many more clauses.
- A store has a literal for each number, made from the same bits, that says that the distance is that of this number.
  The number becomes the stored one if the literal is true, and stays as it is if not.

If the claim gives the numbers of a table, the rows of its cells start as these numbers
([`Check.lean`](../../Matchmark/Prove/Sat/Check.lean)). A choice between two rows that hold numbers that are the
same in every run gets two clauses for each bit in which the numbers differ, and the other bits are known
(`Paths.choose` in [`Place.lean`](../../Matchmark/Prove/Sat/Place.lean)). A table of 256 such words then takes
the solver a fraction of a second; most of the time goes to the checkers.

A store can only have a table if all its cells are separate from the cells of other registers, as
[above](#two-cells-that-may-be-the-same).

The search chooses the table. It follows test runs, and the part of memory that holds the address in the first run
to get there gives the table. The runs also show an address outside of it before the solver is asked. That makes
the reason in the answer name an input.

## Loops without a known limit

A loop with a known limit is unrolled, as [above](#proofs-for-code-with-branches). A loop over a buffer of any
length cannot be unrolled. Its proof uses a *connecting statement*: a statement about a state on the left and one on
the right that is true each time both are at the start of their loops. If it is true when both first get there, and
stays true from one round to the next, then it is true when the loops end, and from there both return with the same
result.

Two proofs of this kind are written by hand in [`Tests/Loops.lean`](../../Tests/Loops.lean), and the judge accepts
them:

- *In step.* One loop counts `i` from 0 to `n` and reads the word at `a0 + 4 * i`. The other moves a pointer from
  `a0` to `a0 + 4 * n`. Both add up the words. The connecting statement says that the left counter is `k`, the right
  pointer is `a0 + 4 * k`, the right end is `a0 + 4 * n`, the two sums are the same, memory is as it was, and the
  other registers are as at the start.
- *Forward and backward.* One loop adds up the words from the first to the last, the other from the last to the
  first. After `i` rounds one has the first `i` words and the other the last `i`, so no sum on the way is equal.
  Each loop is connected with the same function instead: `wordsSum m a k`, the sum of the first `k` words from
  `a`. The forward loop holds `wordsSum k` after `k` rounds, and the backward loop holds the total less `wordsSum n`
  when `n` words are left. Both end with the total.

For each, a test changes one instruction in the code of the claim and shows that the same proof is refused.

The search writes proofs of both kinds itself, for loops with one start each and no loop inside:
[`InStep.lean`](../../Matchmark/Prove/InStep.lean) those of the first kind, and
[`Rounds.lean`](../../Matchmark/Prove/Rounds.lean) both. [How it works](../how-it-works.md#loops-in-step) says which
code that covers and how the connecting statement is found.

### What a proof consists of

[`Loops.lean`](../../Matchmark/Prove/Loops.lean) has what does not depend on the code:

- `Reaches`: a run from one instruction to another in any number of steps.
- `Returns.together`: if a statement about two states with `n` rounds left is true at the start, leads to the same
  statement with `n - 1` rounds left after one round of each loop, and leads to results that agree when no rounds are
  left, then both loops return with results that agree. `Returns.of_rounds` is the same for one loop.
- One lemma for each kind of step, which says what an instruction does, given what decodes there.
- `wordsSum`, with `wordsSum_succ`: the sum of `k + 1` words is the sum of `k` words plus the word at `a + 4 * k`.

The part a program writes depends on the claim:

1. A fact for each instruction, that it decodes to what it is, each proved by `rfl`.
2. The connecting statement, or one statement for each loop if they are connected through a function.
3. A *start* lemma: from the first instruction, each side reaches the start of its loop, and the statement holds
   with as many rounds left as the claim's length register says.
4. A *round* lemma: from the start of the loop with `n + 1` rounds left, each side gets back to the start, and the
   statement holds with `n` rounds left.
5. A *finish* lemma: with no rounds left, each side returns, and the results agree.
6. The verdict, which joins them with `Returns.together` or `Returns.of_rounds`.

The hand proofs and the ones that `InStep.lean` writes prove 3 to 5 with the step lemmas, `simp` and `bv_omega`. That
is quick to check, but a branch inside the loop is not covered. Each such lemma is a piece of code without a loop: from
one place to another, with branches. That is what the search proves with the
[SAT solver](#proofs-for-code-with-branches) for other code, and `Rounds.lean` proves 3 to 5 that way.

### Clauses for a round

The solver gets each of the lemmas 3 to 5 as a problem of the kind it already solves, with a different start and
end. [`Sat/Round.lean`](../../Matchmark/Prove/Sat/Round.lean) has the three problems, and its theorem
`equivalent_of_rounds` turns the three contradictions into the verdict:

- **Start.** The usual start, at instruction 0 with the inputs in their rows. The end is the start of each loop, and
  the solver refutes "a place is open elsewhere, or the statement is false here".
- **Round.** Both sides start at the start of their loop. The registers in the statement get rows made from a few
  new rows: one for each number the statement names, such as `k` and the sum. A register that the statement says
  equals one on the other side gets the same row, and the pointer gets the rows of `a0 + 4 * k`. The registers
  that the statement says are as at the start get the rows of the inputs. Each side does one round, and the solver
  refutes "the loop does not come back, or the statement with `k + 1` is false there". The branch that leaves the
  loop is one of the ways that do not come back, so the condition that a round is left has to hold too.
- **Finish.** Both sides start where the statement holds with no rounds left, and the end is the usual one: the
  results agree.

A loop that reads memory reads at an address calculated from `k`. Unlike a [table](#calculated-addresses), the
buffer has no number of words that the search can go through one by one. So a load from memory that the round has not
written gets a new row for the word, and for two such loads, one on each side, the solver gets the clauses "if the
addresses are equal, so are the words". The Lean proof uses that both read the same memory there. Two loads get them
only if they read the same number of bytes. A literal says that the address is in a part of the claim and a multiple of
the size; a run where it is false is one that does not come back.

If the code stores, the statement says that both sides have the same memory at the start of a step, which may not be
that of the input. Each side then keeps a list of the stores of the step
([`Sat/Stores.lean`](../../Matchmark/Prove/Sat/Stores.lean)). For each there is a literal that says whether the run
did it: it got there, the address is a multiple of the size, and a part of the claim that the code may write has it.

- A load behind stores goes through the list from the oldest store to the newest. If the bytes of a store are none of
  those of the load, the load gets what it would get without the store. If they are the same bytes, it gets the number
  that was stored. If only some of them are the same, nothing is known about what the load gets.
- If the claim says that two parts are `apart`, the solver gets clauses that keep them so. The difference of their
  addresses, less the size of the first, is then below a constant. So a load from one part gets nothing that was
  stored in the other.
- At the end memory has to be the same on both sides again. The solver gets a row for an address, about which nothing
  is known, and works out the byte that each side leaves there. It also has to refute that these two bytes differ.
  The Lean proof puts each address in that row in turn. So the sides may store in another order or in other sizes, such
  as one word on one side and four bytes on the other.

The words that a sum adds up are those of the input, so a statement has no sums if the code stores.

A sum of words is a row too, and the solver never learns what it means. A statement can name two: the sum of the first
`k` words and that of the last `k`. The solver gets a row for each at `k` and at `k + 1`, and the clauses of an addition
that join them with the word at `a0 + 4 * k` for the first, and with the word at `a0 + 4 * (length - (k + 1))` for the
second. That is `wordsSum_succ`, and the Lean proof uses it there. These two words are loads like those of the code, so
the clauses above say that a load at the same address reads the same word. At the start both sums are 0. At the finish
both are the sum of all words, so they are one row.

A loop behind a check has no place that every run gets to with no step done. The theorem
`equivalent_of_rounds_behind_check` takes the verdict apart by the number of steps instead, and has two problems in place
of the start:

- **No step.** The clauses say that the register with the number of steps is 0. Each side is followed from the first
  instruction to its `ret`, and the solver refutes "a place is open elsewhere, or the results differ". An instruction on
  every way round the loop counts as elsewhere, so the search does not follow the loop.
- **The first step.** The clauses say that the register is not 0. Each side is followed from the first instruction to
  where the sides meet, and on from there as often as one step takes. The solver refutes "a place is open elsewhere, or
  the statement with `k = 1` is false here".

The round and the finish stay the same, because the statement does not say how the sides got to where they meet.

The number of rounds left, `n`, is not a row. The statement names it only as "`k` + `n` is the length", so a round
is a problem about `k` and `k + 1`.

### Where functions are defined

`wordsSum` is in `Matchmark/Prove/Loops.lean`, outside the trusted files. A proof can use any function that is
defined there, and the judge checks its definition along with the proof, as it does for any lemma there. The claim
does not mention it: the claim says only that both sides return with the same result. So a wrong function can only
make a proof fail. Each new function comes with the lemma that the solver's clauses stand for, such as
`wordsSum_succ`. The search knows which loops one fits: a loop that adds a word to a register in each round fits a sum
taken from one end, and a sum taken from the other end is the total less a sum from the start.

### How both loops end

`Returns` means that the code returns, so each proof shows that both loops end. The number of rounds left is the
measure: `Returns.together` goes by induction on it, and the round lemma brings it from `n + 1` to `n`. For the
in-step pair it is the length less the counter. For the backward loop it is the counter itself. The search takes it
from the statement: a counter that goes up by one to a limit, or down by one to zero, or a pointer that moves by a
constant to an end. The round has to show that the loop is not left while rounds are left, and the finish that it is
left when none are.

### Statements from test runs

The search runs both sides on test inputs, as it does now, and records the registers each time a side is at the start
of a loop. It then proposes:

- *Which rounds belong together.* If one side goes `c1` rounds for each `c2` of the other in every run, with `c1` and
  `c2` as small as they can be and 16 at most, then a step is `c1` rounds on the left and `c2` on the right. The
  statement is about the starts of steps. The number of steps has to be the value of a register at the start, or that
  value divided by a power of two if the claim says that it is a multiple of it.
- *What is true there.* Every equation that all runs agree on: registers equal across the two sides, a register
  that is its value at the start plus a constant times the counter, a limit, and memory equal to what it was. A side
  with two or four of the other's rounds in one can count its own rounds, from a length that it shifts right in front
  of the loop, and a compiler works out in front of a loop what does not change in it. So a value can be what that code
  calculates from the registers at the start. It is written out in the statement, and the solver gets clauses for it
  in the problem for a step as in the one for the start.
- *A function.* When registers are left over on both sides, they are compared with the sum of the first `k` words and
  with that of the last `k`, which is the total less a `wordsSum`. The words are those that a load in one of the loops
  goes through.

`InStep.lean` proposes the equations, starts both loops from states in which the statement holds, and drops each part
that one step breaks; Lean drops any part it cannot prove as well.

The solver checks a step with the statement. If it finds an input that breaks it, the parts that this input
refutes are dropped, the input is kept, and the next statement is tried on the kept inputs first, as in
[Counter](https://shubhanigupta.github.io/pubs/oopsla20.pdf). Lean checks the result. A wrong guess only costs
time.

A user can help the search with a file of hints. It says which instruction on the left goes with which one on
the right, and what is equal there. Hints are not part of the claim, and no verdict rests on them. They are read
from their own file, because `Matchmark/Trusted/ClaimFile.lean` is trusted.

### What a claim has to say

A part of memory has a size that is a number. A buffer of `n` words, where `n` is in a register, has no such size.
The hand proofs use a claim that says what the claim language can say: `a0` is a multiple of 4, `a1` is below
2<sup>30</sup>, and a part of 2<sup>32</sup> - 4 bytes from `a0` may be read. Both proofs show that only the first
`a1` words are read, but the claim does not ask for that. Code that reads past them, up to the end of that part, but
does not use what it reads can still be `equivalent`. A claim for any length needs a part whose size is a register times a constant, so that
the claim itself forbids reading past the buffer
([planned](../../tasks/parts-sized-by-a-register.md)).

### What gets `unknown`

The search proves loops whose rounds go together one to one, or `c1` to `c2`, with a statement made of equations and
of functions such as `wordsSum`. These changes are not covered, and the answer is `unknown`:

- one loop split in two, such as one that adds up two buffers in one loop against two loops;
- two loops joined into one;
- work done in blocks, as in a loop unrolled four times with a loop for the rest;
- rounds in another order, as in a loop that goes from both ends to the middle. The one case that is covered is a
  sum taken from the other end, through `wordsSum`.

The answer names the loops that the search could not match, by the instruction at which each one starts
(`loopStarts` in `Matchmark/Prove/InStep.lean`).

None of these can be proved with one statement at the start of two loops, because no round on one side goes with one
round on the other. A loop that writes to memory in another order is harder still: the statement would have to say
which of an unlimited number of words have been written.

Planned, in this order:

1. [loops-in-step-from-the-search](../../tasks/loops-in-step-from-the-search.md): the in-step pair, from `matchmark
   compare` to an accepted proof.
2. [rounds-from-the-solver](../../tasks/rounds-from-the-solver.md): the start, round and finish lemmas from the
   solver.
3. [statements-from-runs](../../tasks/statements-from-runs.md): rounds that go `c1` to `c2`, and the refuted
   inputs kept.
4. [sums-from-the-other-end](../../tasks/sums-from-the-other-end.md): the forward and backward pair from the
   search.
5. [parts-sized-by-a-register](../../tasks/parts-sized-by-a-register.md): a part whose size is a register times a
   constant.
6. [loops-that-get-unknown](../../tasks/loops-that-get-unknown.md): the changes above get `unknown` with a reason.
7. [hints-for-loops](../../tasks/hints-for-loops.md): a file of hints.
8. [stores-in-rounds](../../tasks/stores-in-rounds.md): stores in the rounds that the solver proves.
