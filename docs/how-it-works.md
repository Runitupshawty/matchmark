# How it works

A question takes this path through Matchmark. Only the numbered steps in bold can make a verdict wrong.
[What you have to trust](trusted-base.md) lists what a verdict rests on.

```mermaid
flowchart LR
  file[claim file] --> claim
  claim --> search[search]
  search -->|proposed proof| judge
  claim --> judge
  judge -->|accepted| verdict[verdict and certificate]
  judge -->|refused| unknown
  search -->|nothing found| unknown
```

The *judge* is the part that has a proposed proof checked. If the same claim got a verdict before, its
[kept proof](#kept-proofs) goes to the judge first, and the search starts only if the judge refuses it.

1. **The claim file is read** (`Trusted/ClaimFile.lean`). The result is a `Claim`: two lists of
   instruction words, conditions on the inputs and the registers that may differ.
2. The search looks for a proof (`Prove.lean`) in a temporary folder with the few files that a
   proof needs:
   1. It runs both pieces of code on many inputs for a second (`Prove/Different.lean`): zeros, small
      numbers, powers of two, the numbers in the code and their neighbours, then random ones. If the
      results differ for one, that input is made as simple as possible, and Lean proves that it shows
      a difference. For branches and jumps, it follows the actual path with a step limit; inputs on
      which either side does not return within the limit cannot show a difference. If the claim names
      parts of memory, it also tries [what these hold](#differences-in-memory).
   2. For RISC-V, it otherwise looks for a proof that both do the same (`Prove/Equivalent.lean`), and
      [unrolls loops](#loops) for that. It asks a *SAT solver*, a program that searches for a solution to a
      large puzzle of true and false. The puzzle is made so that a solution is an input that shows a
      difference, and such an input is then proved as in the first step. If there is no solution, the
      solver writes down why, and Lean can [check that](#proofs-from-a-sat-solver).
   3. If a test run did not return within the step limit, it tries a proof for [loops in step](#loops-in-step)
      (`Prove/InStep.lean`, `Prove/Rounds.lean`).

   Arm claims go the same way, with `Prove/ArmDifferent.lean` for the first step and
   `Prove/ArmEquivalent.lean` for the second. Both check conditions, registers and any flags the claim
   compares.

   If there is no proof, the answer is `unknown` and says what was in the way. The solver may have found no
   answer in the time allowed, or it found one and Lean did not get through its steps in time. Or the code
   gets to an instruction that the model does not cover. It is then named with an input that leads there. For code
   that multiplies or divides, the solver may name an input that shows no difference.
3. The proof is exported to a file (`Prove/Workshop.lean`). From here on it is only data.
4. **The statement is written down** once more from the claim (`Trusted/Challenge.lean`), in a fresh
   folder with only the trusted files (`Trusted/Project.lean`). Nothing of the search gets there but
   the exported proof.
5. **The judge looks at both** (`Trusted/Judge.lean`): is this a proof of exactly that statement, does it use only
   the permitted axioms (statements taken without proof), and do all proof checkers accept it?
6. **The answer is printed** (`Cli.lean`) and, if you asked for one, a [certificate](certificate.md)
   is written (`Certificate.lean`). `matchmark recheck` starts from it at step 4.

The search files divide the work this way:

| File | What it does |
|---|---|
| `Prove/Obstacle.lean` | Says why there is no verdict for a claim that no search can settle |
| `Prove/Search.lean` | Tries and simplifies inputs for either processor |
| `Prove/Different.lean` | Runs and proves RISC-V differences |
| `Prove/MemoryDifferent.lean` | Finds inputs that show a difference in RISC-V code with memory |
| `Prove/Fast.lean` | Runs RISC-V code in much less time than the processor model. It needs no proof |
| `Prove/ArmDifferent.lean` | Runs and proves Arm differences |
| `Prove/Equivalent.lean` | Looks for a proof that two pieces of RISC-V code do the same |
| `Prove/ArmEquivalent.lean` | Looks for a proof that two pieces of Arm code do the same |
| `Prove/ArmImage.lean` | Turns Arm code into RISC-V code that does the same, and proves that it does |
| `Prove/CallDifferent.lean` | Finds inputs and answers of called functions that show a difference in RISC-V code with calls |
| `Prove/CallEquivalent.lean` | Looks for a proof that two pieces of RISC-V code with calls do the same |
| `Prove/CallLook.lean` | Decides which ways through code with calls a proof follows, and says why one fails |
| `Prove/InStep.lean` | Writes a proof for two RISC-V loops that go round together, from a statement found in test runs |
| `Prove/Rounds.lean`, `Prove/Sat/Round.lean` | The same with the SAT solver, for loops with branches inside |
| `Prove/Sat/Values.lean`, `Prove/Sat/Stores.lean` | The values and the stores in such a round |
| `Prove/Loops.lean` | The lemmas that proofs about loops use: runs between two places, and both loops round by round |
| `Prove/Joined.lean`, `Prove/Run.lean`, `Prove/ArmRun.lean` | Connect a concrete run to the processor model |
| `Prove/Workshop.lean` | Compiles and exports a proposed proof |

## The statement

This is what a verdict means, from [`Trusted/Claim.lean`](../Matchmark/Trusted/Claim.lean):

```lean
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ s, c.Allows s
  sameResult : ∀ s, c.Allows s →
    ∃ a b, Returns c.left (c.parts s.regs) a 0 s ∧
      Returns c.right (c.parts s.regs) b 0 s ∧ c.Agree s.regs a b

def Claim.Different (c : Claim) : Prop :=
  ∃ s a b, c.Allows s ∧ Returns c.left (c.parts s.regs) a 0 s ∧
    Returns c.right (c.parts s.regs) b 0 s ∧ a.Aligned ∧ b.Aligned ∧ ¬ c.Agree s.regs a b
```

`s` holds the registers and memory when the code is entered. `Allows` checks the register conditions and the
numbers that the claim gives for bytes of memory.
`c.parts s.regs` fixes the allowed memory parts from those starting registers. `Returns` says that a side
starts at instruction 0, follows covered steps and gets to a `ret`. Code that runs past its end or reaches an
unsupported instruction does not return in this sense. `Agree` compares the return address, selected
registers, and all memory bytes except those covered only by scratch parts. Both sides start with the same
memory. [Below](#memory) it says which loads and stores a proof of `Equivalent` can have. The judge can check a
proof about any of them.

`a.Aligned` says that the code returned to a multiple of four. All RISC-V processors can do that, and
those without compressed instructions can jump to no other address. So a difference that Matchmark
names shows on every one of them.

`someInput` is there because of a trap: with conditions that no input meets, "all inputs give the
same result" would be true for any two pieces of code.

## Proofs from a SAT solver

The puzzle for the solver is a list of *clauses*. Each one says that at least one of a few bits has
a certain value, such as "bit 3 of row 40 is one, or bit 3 of row 10 is zero". A *row* is a 32-bit
number that turns up on the way: rows 0 to 31 are the registers at the start, and each instruction
adds the rows for its result and its carries. One more clause says that the results differ
somewhere.

When a calculation has the same input rows as an earlier one, the search uses the result row of the earlier
one again. It also shares constant rows, and recognizes swapped inputs for addition, XOR, AND and OR. The
facts about reused rows are part of the proof checked by Lean. If the two runs end in the same rows for every
compared register, there is no need to ask the solver.

Some numbers are the same in every run: those in the instructions, `x0`, and a register for which a
condition says the value. The search calculates with them right away. So `lui` and `addi` that put one
number together take no clauses, and copying a register or adding zero only says that two registers are
in the same row. If a condition says that a register is a multiple of 4, its lowest two bits are known to be
zero, and the same goes for every other power of two. The bits that a shift or a known mask clears are known
to be zero too. An operation on the same row twice can also simplify without knowing its value: XOR,
subtraction, comparisons and remainders give zero; AND and OR keep the row. A branch comparing a row with
itself has one way. A branch that compares two known numbers also has one way and not two.

A shift by a constant takes one row: each bit of the result is a bit of the other number, or it is known. A
shift by a register takes a row for each of the five bits of the amount.

Of each sum the search remembers which rows it adds up, how many times each of them, and a constant. This is
its *total*. A row that is a sum itself does not appear there, only the rows that it adds up. So the same sum
has the same total, whichever way it was added up. Subtracting a row is adding it 2^32 - 1 times, and a shift
to the left by a constant is a multiplication. This settles these questions without the solver:

- Is this sum there already? Then it is in the same row. After `addi sp, sp, -32` and `addi sp, sp, 32`,
  `sp` is in the row that it had before. A loop that adds up an array from the first element to the last
  ends in the same row as one that goes from the last to the first.
- Is only a constant left? Then the number is the same in every run, as in `(a + b) - a - b`.
- Do two sums differ by a constant? Then a branch that asks whether they are equal has one way, as at the
  end of a loop that moves a pointer. Which of the two is smaller depends on the rows, because a sum can
  pass the highest address and go on at zero. The solver decides that.
- Do two sums differ by one row and a constant? Then a branch that asks whether they are equal compares this row with
  a number. So a loop that ends when the pointer `p + i` is `p + n` asks the same as one that ends when `i` is `n`.

A total is one large number, with 64 bits for the constant and 64 bits for each row. To add up two sums, the
proof checkers add two such numbers. That is one step for them, no matter how many rows there are. Only the
first 4,095 rows have a place in a total. A sum with a row behind them is a number like any other.

Some code is right only because a number on the way is small. Code that divides by three, for example, takes an
estimate `q` of `x / 3`, made of shifts and sums. Then it corrects `q` by a third of `r = x - 3 * q`, which it calculates
as `(r * 11) >> 5`. That is a third of `r` only if `r` is below 32. A SAT solver does not find out in a reasonable time how
large `r` can be, so the search works it out:

- A shift to the right by `k` divides by 2^k and loses less than one. So `x >> 2` is a quarter of `x`, up to an error
  with known limits.
- The same holds for sums and differences of such numbers. Their errors add up. The search keeps the errors as whole
  numbers, for a multiple of the result, so nothing is rounded.
- In `x - 3 * q` the multiples of `x` nearly cancel out, and mostly the errors are left. In the example `r` is at most
  15.

Then the solver is told that the highest bits of `r` are zero, here all but the lowest four. This counts only if no sum
on the way is too large for 32 bits and no difference is negative. The limits themselves show that too.

Code with branches is followed along all its ways. Each way has a *guard*, a bit that is one if the run
goes there. A branch makes two ways out of one. Where two ways meet, they become one again: a register
that is in different rows on them gets a new row, which holds the number of the way that the run took. The
search goes on at the first instruction in the code that a way has got to, so both ways of an `if` have met
before the code behind it is looked at. In the end they have all met behind the last instruction.
A way that has not is part of the clause about the results: they differ somewhere, or the run is still on
this way.

### Products and quotients

A product of two unknown numbers is too hard for a SAT solver. So for the eight instructions that multiply or divide,
there are no clauses that say how the result comes about. This is what the search knows about it:

- The same instruction with the same two rows gives the same row. It does not matter what the code does with the result.
  For `mul`, `mulh` and `mulhu`, the two rows may be swapped.
- `mul` with a constant has a total, like a sum: ten times `x` is ten times the row of `x`, whether it comes from `mul`
  or from shifts and sums.
- `mul` with a power of two is a shift to the left, `divu` a shift to the right, and `remu` keeps the lowest bits.
- If both numbers are the same in every run, so is the result.

For any other result, the solver may choose what it likes. That can only make a proof fail: if there is a contradiction
for every number, there is one for the right number too. But the solver may name an input for which only its own choice
makes a difference. A run with this input shows that, and the answer is `unknown`. This happens if

- the two numbers are the same, but in different rows, as in `(a + b) * c` with another way to add `a` and `b` that only
  the solver sees through,
- the products are grouped differently, as in `a * b * c` and `a * (b * c)`, or in `(a + b) * c` and `a * c + b * c`,
- the result depends on some bits of a product, as with the lowest bit of `a * b`
  ([planned](../tasks/bits-of-products.md) for products with a constant), or
- a division became a multiplication, which compilers do if the divisor is a constant
  ([planned](../tasks/divisions-by-constants.md)).

### Loops

A loop goes back to an earlier instruction. So its start gets its turn again and again, and the loop is
unrolled round by round. If the number of rounds is the same for every input, the search calculates with the
counter, follows the branch at the end of the loop one way only, and gets out of the loop by itself. The same
goes for a loop that moves a pointer until it is equal to an end address, if both have the same start.

A loop can go back to its start from several places, for example with a `continue`. Then its start gets its turn
after all other instructions of the loop, so that all ways have met there before the next round begins. If one
of them were a round ahead, the counter would depend on the way, and the search would no longer know it.

In a loop over a string in which a backslash takes the next character along, some rounds go on by one byte and
others by two. Ways that meet there with different pointers stay apart, and the one with the smaller pointer goes on
first. So the search knows each address, and ways that have come equally far still become one.

The pointer can also go on by the result of a comparison, without a branch. If an address depends on such a result, the
search follows two ways from there, one with 0 and one with 1.

If the number depends on the input, there is always a way that stays in the loop, and the code behind the
loop would never get its turn. So after some rounds the search *gives up* this way: it does not follow it any
further, and goes on with the others. The way remains part of the clause about the results, so the solver has
to show that no input needs another round. If one does, there is no proof, whatever number of rounds was
chosen. That is why a loop that never ends for some input cannot get `equivalent`.

The search learns from test runs how many rounds are enough. They start with the inputs that took the most
steps in the first search, and a loop is followed as long as one of them is in it. If another input needs more
rounds, the solver names it. It becomes a test run too, and the search starts again. The clauses do not say
which parts of memory are apart. So if the named input breaks such a condition, the search moves the parts to
other addresses first and leaves the other registers alone.

The same goes for a way that leads to an instruction that the model does not cover, or to a load or store that the
search does not follow. If no test run takes it, it is given up, and the solver has to show that no input takes it.
A branch that can lead out of the code is followed both ways, and the way
out is given up at once. If a test run or an input that the solver names leaves the code there, the answer is
`unknown` and says so.

There are three limits. For every input, each side has to return within 4,096 steps, or there is no `equivalent`.
If no input shows a difference either, the answer is `unknown` and names an input that needs more. All ways
through one side together may take four times as many steps. The third limit is on what they change on the way: a loop
that writes one more word in each round may go some hundred rounds, because the clauses follow every word in each.

### Loops in step

When a test run gets to one of these limits and no input shows a difference, the search tries one more kind of
proof, for two loops that go round together. A loop that counts up to a limit and one that moves a pointer to an end
address are such a pair. So are a loop that adds up one word in a round and one that adds up two
([example](../examples/loops-two-to-one/README.md)): two rounds on one side go with one on the other. The proof counts
in *steps*: in each, a side goes a fixed number of rounds, 16 at most. There are two ways to prove it, from the same
statement about both loops:

- *With tactics*, in [`InStep.lean`](../Matchmark/Prove/InStep.lean). Each side has code without branches up to its
  loop, one loop with one way back to its start and one way out, and code without branches from there to `ret`.
- *With the SAT solver*, in [`Rounds.lean`](../Matchmark/Prove/Rounds.lean). Each side has one loop, and there may be
  branches inside it and around it, as long as every way round goes through the same start. The loop may be entered
  at a test at its end. Only this way covers sums of words and loops behind a check (both below).

The tactics go first, with half the time. Where both ways work, the tactic proof is found and judged two to four times
as fast. Other code keeps the answer of the search above, and the answer says which side is not covered and why.

The proof rests on a *connecting statement*: what is true each time both sides are at the start of their loops after
`k` steps. The search takes it from test runs. It counts the rounds of both sides, which gives the rounds in a step,
records the registers at the start of each step, and keeps:

- the register whose value at the start is the number of steps, or that number times a power of two. For a power above
  1, the claim has to say that the register is a multiple of it,
- registers that are a sum of at most two registers at the start, each times a small power of two, plus a
  constant and a constant times `k`, on either side,
- registers that are equal on both sides,
- registers that are such a sum plus or minus the sum of the first `k` words, or of the last `k`, if nothing else fits
  a register on each side. The words are those that a load in one of the loops reads, one behind the other in memory
  and one in each step,
- memory as at the start on both sides, or the same on both if one of them stores.

So one side can add up words from the first to the last, and the other from the last to the first
([example](../examples/sum-forward-backward/README.md)). No sum on the way is the same, but both are the sum of all
words when no steps are left. For the solver, the two sums are new rows, and each step adds one word to each of them.

Compilers turn `while (i < n)` into a check that returns if there is nothing to do, and a loop behind it with the test
at its end ([example](../examples/loops-behind-a-check/README.md)). A run without a step never gets to such a loop. So
if a side can return without its loop, the sides first meet when one step is done. That side meets the other at the
branch at the end of its rounds, and a side that always gets to its loop meets it at the start of the next round. The
proof then has one more lemma, `idle`: if there is no step to do, both sides return and agree. The `start` lemma goes up
to the end of the first step, and the other two are the same as without a check.

The search then starts both loops from states in which the statement holds, with any values in the registers that it
does not fix, and drops each part that one step breaks. The proof has a `start`, a `round` and a `finish` lemma, and the
verdict joins them with `Returns.together`. The tactic proof follows the instructions with the step lemmas of
[`Loops.lean`](../Matchmark/Prove/Loops.lean) and closes each goal with `simp` and `bv_omega`. If Lean refuses a part of
the statement, the search drops it and tries again. The other proof asks the solver one question for each lemma, and
Lean checks the answers. Test runs can agree on something that is false, such as that a register stays 0 which only one
rare word in memory changes. The solver then names a state that breaks it. The search goes one step from there, drops
the parts that are false afterwards, and keeps the state: each later statement has to hold there before the solver is
asked again. If this drops the same value from a register on each side, the search asks whether the two are equal: a
count of the words that are 7 is 0 on both sides in every test run, and the same on both sides in any other run. The
[design](design/beyond-straight-line.md#loops-without-a-known-limit) says more.

### Using decisions again

The search remembers by which condition it chose between which two rows,
and it recognizes the same choice turned around: `if (a < b) x = c; else x = d;` and
`if (a >= b) x = d; else x = c;` leave `x` in the same row. Two ways that parted at one branch get back the
guard from before the branch when they meet, so the code behind an `if` is no harder than the code before it.
Two builds of a function that make the same decisions in the same order therefore end in the same rows, no
matter how many branches they have.

### Memory

A *cell* is four bytes of memory that the code uses. It has a row, as if it were one more register. At the start
this row is the number that is there, and it is the same on both sides. If the claim gives the numbers of all bytes
of a cell, its row starts as that number, as a number in the code does. A store puts the row of the register
into the cell, and a load puts the row of the cell into the register. So loads and stores take no clauses. A
register that is saved on the stack and restored is back in the row that it had, and two stores to different
cells may come in either order.

Where the code on one side loads or stores one or two bytes, each byte is a cell of its own. A load of several
bytes then needs a row for the number that they are together, and a store needs a row for each byte of the
number. Clauses say which bits are the same. The search uses these rows again for the same bytes, so a word that
is stored and loaded is back in its row here too.

Most addresses are what a register holds at the start, plus a constant. The search remembers this of
every sum, so it knows the cell of such a load or store, also in a loop that moves a pointer through an
array. It goes through both sides to collect the cells before it asks the solver. The constants and the
claim answer three questions about each cell:

- Are all its bytes in a part of memory that the claim names? For a store, this has to be a part that the code
  may write to.
- Is its address a multiple of four, if the code loads or stores a word there? For a halfword it has to be a
  multiple of two. This takes a condition of the claim about the register.
- Can a store change another cell? It cannot change one with the same register, because their constants are far
  enough from each other. It cannot change one with another register if the claim keeps two parts `apart` and
  each of the two cells is in one of them.

At the end the cells are compared like registers. A cell does not count if all its bytes are in `scratch` parts
and in no others. With a stack and a buffer in one claim, this takes the condition that the two are `apart`.

If the claim does not say enough, the answer is `unknown`, and the reason names the instruction and what is
missing.

### Exclusive or of bits

Checksums such as CRC-32 only shift, mask and combine with exclusive or. Every bit of their result is then the
exclusive or of some bits of the input. The search keeps for each row which bits these are, its *mix*, and two results
with the same mix are in the same row. So a CRC that takes one bit at a time ends in the same row as one that takes
eight bits at a time, without a step of the solver. A mix is one natural number with 32 bits for each bit of the first
512 rows, because the checkers do an exclusive or of two large numbers in one step.

### Tables

In `table[x & 15]` the address depends on the input, so no single cell belongs to this load. Test runs say which part
of memory it is in, and all numbers of that part become its *table*. A new row holds how far the address is behind the
start of the table. The highest bit of this number that counts chooses between the two halves of the table, the next
one between the halves of these, down to one number. So a load from a table of 16 words takes 15 choices. A store
takes one choice for each number of the table: between the old number and the stored one.

The clauses also have the case that the address is outside of the table or between two of its numbers. The solver has
to show that this cannot happen, from the conditions of the claim or from the code, as with `x & 15`. If the index
can be 16, there is no proof, and the reason names an input for which the code leaves the table. If the row is known
to have ones only in bits that keep the address in the table, as after a mask, there is nothing to show.

In some tables with given numbers, each bit of the index changes the same bits of the number, whatever the other bits
are. The table of a CRC is one, and so is any table whose numbers come from the index by shifts and exclusive ors. The
search finds these tables by looking at the numbers. A load then takes no choices, but for each bit of the index one
exclusive or with a number that is zero if the bit is zero. For 256 words that is eight in place of 255.

- A table has at most 256 numbers. Behind that the answer is `unknown`.
- A load or store has one table: one part of memory, the same in every run. All numbers of the table have the size
  that the instruction loads or stores, one behind the other from the first in the part whose address fits.
- Stores make long proofs. A store to a table of 64 words and a load from it take about a minute, with 128 words two
  minutes and 7 GB of memory, and with 256 words five minutes and 19 GB, which is close to the time that the checkers
  have. A load alone from 256 words takes 22 seconds.
- If the claim gives the numbers of a table, each of its cells starts as its number. A choice between two numbers
  takes clauses only for the bits in which they differ, two for each, and the other bits are known. So a table of
  squares is `equivalent` to code that calculates them, and with one wrong square the answer is `different` and
  names an index that reads it. A store into such a table replaces the number, also at an address that depends on
  the input.
- Where the claim gives only some bytes of what a load reads, or no numbers at all, the proof is for all numbers
  that could be there. A pair that is the same only because of the given numbers then gets `unknown`.

Two examples are [`table-lookup`](../examples/table-lookup/) and [`store-then-load`](../examples/store-then-load/).

### Differences in memory

An input also says what is in memory: some bytes, and zero everywhere else. The search for a difference follows
loads and stores of every size, at every address that the claim allows. It learns from runs which bytes count:

1. It puts the parts of memory that the claim names far from each other, runs both sides and notes each load and
   store. The bytes at these places are now values that it can change, like registers.
2. It tries zeros, small numbers, the numbers in the code and what the code calculates in its first steps, in
   registers and in these bytes, then random numbers. A register that has to hold a multiple of a number starts at
   that number, not at zero, so a loop that goes round so many times comes to its loads and stores.
3. It also moves a register so that a load or store through it falls on one through another register. This finds
   what is only wrong if two parts overlap. All inputs meet the conditions of the claim, so an `apart` condition
   rules these out.

Bytes with numbers that the claim gives hold them in every input that is tried, also after a part is moved and
after the input is made simpler. If two parts with given numbers share a byte and give it two different numbers, no
input counts, and the answer is `unknown` with that reason. Parts that give a shared byte the same number are fine.

An input that shows a difference is made as simple as possible: few registers and bytes that are not zero, and
small numbers. Then it is run again on the processor model, and Lean proves that it shows the difference.
Two of the [examples](../examples/README.md): the input for [`sum-nine-of-ten`](../examples/sum-nine-of-ten/) has a
one in the word that one side leaves out, and the input for
[`stores-in-other-order`](../examples/stores-in-other-order/) has the same address in both registers.

### Arm code

Arm code has no clauses of its own. Each Arm instruction is written down as a few of the calculations that
RISC-V has, one for its result and some for the flags, and from then on everything is the same: the rows,
the clauses, the reuse of earlier results and the comparison at the end. A theorem says that these
calculations end with exactly what the Arm model returns with. They need 32 registers, as on RISC-V: a zero, one
that stays free for the address to return to, `r0` to `lr`, one for each flag, and some for numbers on the way.

Comparisons calculate flags without writing an Arm register. Register shifts and rotations use the low eight
bits of the amount and calculate the carry flag from the last bit shifted out. Sums and differences with a
carry take C from its row as one more number, 0 or 1; `sbcs` adds that and the inverse of `Rm`. Extending a
byte or a halfword is a mask, or a shift up and a shift back with the sign. Reversing bytes is shifts, masks and
`or`.

A flag is one bit of its row: the highest bit for N, C and V, because the sign of a number is there and the
last carry too, and the lowest bit for Z. At the end the other bits of these rows are set to zero, so that
they can be compared like any other register. If the claim does not compare flags and no instruction reads C,
nothing is calculated for them. Two details of the flags:

- C after `subs` says that nothing was borrowed. The clauses take `a - b` as `a + ~b + 1`, whose carry says
  just that.
- `lsrs` uses the lowest eight bits of the amount, and RISC-V only five. So another comparison finds amounts
  from 32 on, for which the result is zero. C is the last bit that was shifted out. It stays as it was if the
  amount is 0, and it is zero from 33 on. A shift to the right by a constant needs no comparison: its amount
  is a number from 1 to 32, and the instruction says 0 for 32.

`mov` and `add` copy or add whole rows. One that writes `sp` then masks its row with `0xfffffffc`, as the
processor clears the lowest two bits.

`bx lr` returns only if the lowest bit of `lr` is one. So the last clause also says that this bit could be
zero at the end of either side, and the clauses contradict each other only if the conditions of the claim rule
that out. The final values of `lr` are compared like the other registers, so the two sides return to the same
place. If the lowest bit is all that is missing, the answer is `unknown` and says so.

The clauses let `sp` hold any value at the start. If the solver finds a difference only with an `sp` that is
not a multiple of four, it is asked again with bits 0 and 1 of `sp` fixed to zero. If the clauses then
contradict each other, the answer is `unknown` and names the two conditions that the claim is missing.

Covered are the instructions of the [Arm model](../Matchmark/Trusted/Armv6M.lean), up to the first `bx lr`.
Code with a branch, or that returns through another register, has no clauses. If the search for a difference finds
none there, the answer is `unknown` and names that instruction.

### From the solver's answer to a proof

If the clauses cannot all be true together, the solver proves it by *resolution*: from "A or B" and "not A or C"
follows "B or C". Many such steps lead to the empty clause, which nothing can make true. Each step becomes a
clause together with the proof that it follows from the puzzle. So the proof for a claim is one long term (an
expression in Lean), made from the solver's steps, and a theorem that says what it means if the last clause is
empty. The files in `Matchmark/Prove/Sat/` do this:

| File | What it has |
|---|---|
| `Resolution.lean` | Clauses as numbers, and derived clauses, which come with the proof that they follow |
| `Rows.lean` | How bits of rows are numbered, and clauses that repeat for each bit |
| `Bitwise.lean`, `Sum.lean`, `Shift.lean`, `Compare.lean`, `Choice.lean` | The clauses for bitwise operations, sums, shifts, comparisons and for one of two rows, and the proofs that they are true |
| `Operations.lean` | Which rows and clauses each operation gets |
| `Index.lean` | Many short lists in place of a long one, so that Lean's kernel finds an earlier result, an instruction or the row of a register quickly |
| `Total.lean` | Sums: which rows they add up, how many times each of them, and a constant |
| `Span.lean` | How large a number can be that shifts and sums make from another one |
| `Mix.lean` | Exclusive ors: which bits of which rows they combine, and a constant |
| `Step.lean` | What an instruction does to the rows of the registers, what it can calculate right away, and which earlier results it uses again |
| `Memory.lean` | The cells of memory: what the claim allows for each, and that a store to one leaves the others alone |
| `Place.lean` | The places in the code that a run can be at, and the comparisons, guards and choices that are used again |
| `Bytes.lean` | The row of a number that is loaded as several bytes, and the rows of the bytes of a number that is stored |
| `Access.lean` | What one instruction does to the rows of a place: a calculation, or a load or store at a register's first value plus a constant |
| `Linear.lean` | Tables in which each bit of the index changes the same bits of the number |
| `Lookup.lean` | Loads and stores in a table: the choice between its numbers, and whether the address is that of one of them |
| `Paths.lean` | Follows one side along all its ways: a branch makes two places out of one, and so can a result that is 0 or 1. Two that meet become one, and a place can be given up |
| `Check.lean` | The clauses of a whole claim, and the theorem: if the empty clause follows, both sides do the same |
| `Half.lean` | Code with calls: the rows of one side, for its registers and the bytes of memory that are known |
| `Keys.lean` | Code with calls: names for the bytes of memory, which of them the code may use, and which ranges share no byte |
| `CallRun.lean` | Code with calls: what an instruction does to the rows of one side and to the bytes that both sides have in common, up to the next call or the end |
| `CallDemand.lean` | Code with calls: the conditions of a called function as pairs of rows |
| `CallMemory.lean` | Code with calls: where the memory of a called function is, what has to be the same in it, and what is known after the call |
| `CallEvent.lean` | Code with calls: what has to be the same at a call, and the rows that a call makes new |
| `CallWays.lean` | Code with calls: the two ways behind a branch, and which runs a goal is about |
| `CallWalk.lean` | Code with calls: both sides from call to call, along all their ways |
| `CallProblem.lean` | What `Check.lean` does, for a claim with calls |
| `Arm.lean` | Arm instructions as calculations that already have clauses, and the proof that these do the same |
| `ArmCheck.lean` | What `Check.lean` does, for an Arm claim. It takes the comparison at the end from there |
| `Turns.lean` | Says in which order to go through code with loops that go back from several places. It needs no proof |
| `Apart.lean` | Finds out which ways have to stay apart, and which results need two ways, so that each address is known. It needs no proof |
| `Plan.lean` | Decides from test runs how far to follow a loop, and collects the cells and tables of memory. It needs no proof |
| `Solve.lean` | Asks the solver and turns its answer into steps. It needs no proof |
| `Load.lean` | Makes one term of Lean from the steps |

How fast Lean's kernel and the other checkers get through such a term depends on its form. They keep
everything they have calculated, and look it up again. So a clause that is used more than once gets a
name as soon as it is calculated, no name is inside many others, and no two clauses may look alike to the
tables that the checkers keep. A clause that is used only once gets no name, because a name costs the
checkers as much time as several resolutions. The comments in `Resolution.lean` and `Load.lean` say how
this is done. The solver is told to look for a short proof, because checking one takes much longer than
finding it.

The checkers also work out the clauses themselves, by running the functions in the files above. Each time
they replace the name of a definition by what it stands for, that takes time and memory. So a function that
runs at every step, such as a search in one of the tables, is written with the recursors that Lean makes for
every data type, such as `List.rec` and `Bool.rec`, and with functions for numbers that the checkers have
built in, such as `Nat.beq` and `Nat.mod`. A level of a table then takes two replacements. With `match`, `if`,
`%` and `==` it takes ten. Lean does not compile recursors, so such a function has a second definition for
compiled code, and a theorem marked `@[csimp]` says that both are equal. `Index.lean` has examples.

Long code has many clauses, and a proof often uses few of them. So the checkers work out the table of all
clauses (`Families.ofList` in `Rows.lean`) only where a step of the proof asks for a clause. What they have
worked out once, they find again.

To cover another RISC-V instruction, put its clauses and their proof in a file of its own, next to
`Sum.lean`, and add that file to `files` in `Matchmark/Prove/Library.lean`. Then add the instruction to
`opRows`, `opSize` and `opFamilies` in `Operations.lean` and extend the two proofs about them. Nothing
else has to change.

To cover another Arm instruction that only calculates, add its calculations to `translate` in `Arm.lean` and
extend the proof of `translate_like`, which says that they do the same as the model.

## How long it takes

Between 5 and 20 seconds on a fast computer, longer on a small one and for code with several branches. A
recheck takes about 4 seconds. For the hardest of the [compiler pairs](../benchmarks/arithmetic/README.md)
the solver needs 60,000 steps. They take about 40 seconds, and most of that is for the checkers.
An unrolled loop is long code. The examples [`crc32-loop`](../examples/crc32-loop/),
[`leading-zeros`](../examples/leading-zeros/) and [`bit-count-loop`](../examples/bit-count-loop/), with up to 32
rounds each, take between half a minute and a minute and a half.
The search stops after a minute, or after the time you give with `--seconds`.

If the proof was [kept](#kept-proofs), the answer takes about as long as a recheck.

The first search of a new version takes a few seconds more. It compiles the lemmas (small theorems) that
proofs use and keeps them in `$XDG_CACHE_HOME/matchmark` if that setting is present. Otherwise it uses
`~/.cache/matchmark` on Linux and macOS, or `%LOCALAPPDATA%\matchmark` on Windows. If no cache
folder is available, the lemmas are compiled for that run alone.

## Kept proofs

`matchmark compare` keeps the [certificate](certificate.md) of each verdict in the folder `answers` of the
[cache folder](#how-long-it-takes). When the same claim comes again, it needs no search, and the answer says
that a kept proof was used (`Prove/Kept.lean`).

**The judge checks a kept proof every time**, together with the claim that you ask about. It makes
no difference to the judge where a proof comes from. So files that were damaged, mixed up or replaced on
purpose cannot lead to a wrong verdict. They are refused and the search starts.

- `--fresh` searches in any case. It does not look at the kept proofs and adds nothing to them.
- `unknown` is not kept. The same claim is searched again, and more time or a newer version can settle it.
- The name of an entry is a hash, a number calculated from the claim, the version of Matchmark and Lean, and
  the files that give a verdict its meaning. The same code with other conditions is another claim, and so is
  the same claim after a change to the processor model.
- Proofs above 64 MB are not kept. All entries together take at most 1 GB, and those that were not used for the
  longest time are deleted first. You can delete the folder whenever no search is running.
- Each certificate includes the claim with its machine code. Whoever can read the folder can read that code.
- Only one run at a time works in the folder, for as long as it takes to copy a proof. The search and the judge do
  not hold up others. Two runs that ask the same at the same time both search, and one of the proofs is kept.
- If the folder cannot be used, nothing is kept and nothing else changes.

## For programs

`--json` gives the same answer as a JSON object. The exit code is 0 for `equivalent`, 1 for
`different`, 2 for `unknown` or a rejected certificate and 3 for an error. So a script that only
looks for 0 can never take anything else for a yes. `"keptProof": true` is there if a kept proof was used.

`--markdown` is for people who read the answer on GitHub, in a pull request or in the summary of a run. It says
the same as the text without it, and shows the conditions and the instructions of both sides as well. After
`rejected` and `error` only the reason follows. Text that comes from a file or from another program stands in
blocks of code, so it cannot pass for a part of the answer.
