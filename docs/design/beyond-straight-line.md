# Branches, memory and loops

How Matchmark gets from code that only calculates to whole functions
([milestone 3](../roadmap.md#3-whole-functions)). This is a plan. The definitions in it have been
tried out in Lean: they compile, a run has at most one result, an absolute value with a branch
returns what it should, and a number stored in memory comes back when it is loaded. All of that uses
only Lean's three standard axioms. The search for proofs works for code with branches. For memory and for
loops it has not been tried yet.

## What does not change

`equivalent` still means: for every input that counts, both pieces of code return, and with the same
results. Code that runs forever, leaves its own instructions or does something the model does not
cover never returns, so it cannot be `equivalent` or `different`.

## What a run is

A run is a chain of steps from one instruction to another. An instruction is named by its place in the
list: 0, 1, 2 and so on. This much is [in place](../../Matchmark/Trusted/RV32.lean), with the registers
and memory together in the state.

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

`Claim.Equivalent` and `Claim.Different` say `Returns c.left a 0 s` for "started in the state `s`, the
left code ends with `a`". They exclude each other because a run has at most one result.

There is no limit on the number of steps in these definitions. The limit is a matter of the search:
`runFor n` runs at most `n` steps, and if it ends, the code `Returns`.

- **Branches and jumps** (`beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu` and `jal x0`) go to
  `4 * index + offset` bytes from the start. If that is not the start of an instruction of the same
  list, the step is not covered.
- **Several `ret`s** are fine, and so is code that is never reached.
- **Calls** (`jal` and `jalr` that keep a return address) and `auipc` are not covered. They need to
  know at which address the code is. This is a later step.

## Memory

Memory gives a byte for each address. Numbers of two and four bytes are stored with the lowest byte
first. Addresses go around at 2^32, as the RISC-V manual says.

The claim names the parts of memory that the code may use. The [statement](../../Matchmark/Trusted/Claim.lean)
has them already. Claim files cannot name them yet, and the searches do not handle them. In a claim file it
will look like this:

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
  condition: `{"apart": ["text", "sum"]}`. The statement does not have this condition yet.
- A pointer to four-byte numbers needs a condition too: `{"register": "a0", "multipleOf": 4}`. The statement
  does not have this one yet either.

What this leaves out has to stand next to every verdict: memory is plain memory (no devices, no other
threads, no interrupts), and the code does not change itself.

## Proofs for code with branches

This is in place, in [`Place.lean`](../../Matchmark/Prove/Sat/Place.lean),
[`Paths.lean`](../../Matchmark/Prove/Sat/Paths.lean) and
[`Check.lean`](../../Matchmark/Prove/Sat/Check.lean). The way through the
[SAT solver](../how-it-works.md#proofs-from-a-sat-solver) is the same as for code that only calculates.
There it follows one state: which row each register is in. With branches there are several *open places*:

```lean
structure Place where
  index : Nat          -- the next instruction
  guard : Lit          -- a bit that is one if the run gets here
  row : Nat → Nat      -- which row holds each register, if it does
```

The search and the check go through the code in the same way: take the open place with the smallest
index, and do one instruction there.

- **An instruction that calculates** adds its rows, as in code without branches. If the run does not get
  here, these rows hold numbers that mean nothing. That does no harm, because the clauses about them are
  still true.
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
loop, round by round. So a loop with a known largest number of rounds needs nothing new except a
limit on the number of steps: after the last round, the solver shows that the way back to the start
of the loop is impossible. If the number of rounds is the same for every input, the solver is not
even asked. The search knows the counter in each round, so it follows the branch at the end of the
loop one way only, and the loop gets the rows that the same code has without a loop.

## Proofs for code with memory

Each open place also keeps the list of stores so far. A load gets a new row for each byte. If the
address is the same as that of an earlier store, it is the stored byte. If it is not, it is what was
there at the start, and two loads from the same address at the start give the same byte.

Most addresses are a register at the start plus a constant, such as `sp + 12`. Two of those with the
same register are equal exactly if their constants are. The check can decide that by itself, without
the solver, and this makes stack frames cheap.

## Loops without a known limit

A loop over a buffer of any length cannot be unrolled. Its proof needs a statement that is true each
time both loops are at their start, such as "both have added up the first `i` bytes, and `i` is the
same". Such a statement connects a place on the left with one on the right. If it is true at the
start and stays true from one round to the next, it is true at the end. One more number has to get
smaller with each round, so that both loops end.

The rounds are proved as above. New is how to find the statement: first from values that are equal in
test runs, later perhaps with an AI. A wrong guess only costs time.

## Order

1. A run as a chain of steps, still without new instructions. This is done.
2. Branches and jumps in the model, then in the search for proofs. This is done for code that only goes
   forward. Loops with a known limit come next.
3. Memory in the model, in claim files and in the search.
4. Loops without a known limit.

The [tasks](../../tasks/README.md) of milestone 3 follow this order. Each change to `Matchmark/Trusted/`
is a pull request of its own.
