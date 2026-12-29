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

A store can only have a table if all its cells are separate from the cells of other registers, as
[above](#two-cells-that-may-be-the-same).

The search chooses the table. It follows test runs, and the part of memory that holds the address in the first run
to get there gives the table. The runs also show an address outside of it before the solver is asked. That makes
the reason in the answer name an input.

## Loops without a known limit

Planned: [loops-without-a-limit](../../tasks/loops-without-a-limit.md).

A loop with a known limit is unrolled, as [above](#proofs-for-code-with-branches). A loop over a buffer of any
length cannot be unrolled. Its proof needs a statement that connects both loops and is true each time both
are at their start, such as "both have added up the first `i` bytes, and `i` is the same". Such a statement
connects a place on the left with one on the right. If it is true at the start and stays true from one round
to the next, it is true at the end. One more number has to get smaller with each round, so that both loops
end.

The rounds are proved as above. The search proposes the statement from test runs, for example from values
that are equal in them, and Lean checks it. A wrong guess only costs time.

Two loops that add up the same buffer from the front and from the back have no equal sums on the way: after `i`
rounds one has the first `i` elements and the other the last `i`. Each loop is then connected with the same
mathematical function, here the sum of a range of elements, and both end with the sum of the whole buffer.

A user can help the search with a file of hints. It says which instruction on the left goes with which one on
the right, and what is equal there. Hints are not part of the claim, and no verdict rests on them.
