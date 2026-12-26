# 2. One strict meaning for each answer

*Decided on 25 December 2026.*

`equivalent` and `different` always mean the same thing: Lean's checkers have accepted a proof of
exactly that statement, and the proof uses no axioms besides Lean's three standard ones. Everything
else is `unknown`. There are no weaker grades such as "probably" or "a solver says so".

## Why

- An answer that comes in several strengths gets read as the strongest one.
- The usual shortcut would be to believe a *SAT solver*, a program that searches for a solution to
  a huge puzzle of true and false. Lean's `bv_decide` runs one and checks its result with compiled
  code. That adds an axiom that says "I believe the compiled program", and then one mistake in the
  compiler could prove anything. No proof with such an axiom gets a verdict here.
- What a solver finds is still useful: it is a hint. When it finds an input that shows a difference,
  the input is run in the processor model, and that run is what gets proved.

## What it costs

Some questions that a solver settles in a second stay `unknown`, with that reason. The way out is to
[check the solver's steps](../how-it-works.md#proofs-from-a-sat-solver) in Lean's kernel, without the
axiom. That takes more work for each instruction and more time for each proof.

## What would change the decision

Nothing we can think of. A weaker answer may be useful one day, but then it needs another word.
