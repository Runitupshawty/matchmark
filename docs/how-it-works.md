# How it works

This is the way of a question through Matchmark. Only the steps in bold can make a verdict wrong.
[What you have to trust](trusted-base.md) goes into that.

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

1. **The claim file is read** (`Trusted/ClaimFile.lean`). The result is a `Claim`: two lists of
   instruction words, conditions on the inputs and the registers that may differ.
2. The search looks for a proof (`Prove.lean`), in a throwaway folder with the few files that a
   proof needs:
   1. It runs both pieces of code on many inputs for a second (`Prove/Different.lean`): zeros, small
      numbers, powers of two, the numbers in the code and their neighbours, then random ones. If the
      results differ for one, that input is made as simple as possible, and Lean proves that it shows
      a difference.
   2. Otherwise it writes a proof that both do the same (`Prove/Equivalent.lean`). The proof runs
      both sides on unknown register values. That leaves equations between 32-bit numbers, and
      Lean's tactics try to prove them.
   3. If some equation stays open, a SAT solver is asked. It may name an input that shows a
      difference, and that input is then proved as in the first step. If it says that there is none,
      this is worth telling, but it is not a proof, and the answer is `unknown`.
3. The proof is exported to a file (`Prove/Workshop.lean`). From here on it is only data.
4. **The statement is written down** once more from the claim (`Trusted/Challenge.lean`), in a fresh
   folder with only the trusted files (`Trusted/Project.lean`). Nothing of the search gets there but
   the exported proof.
5. **The judge looks at both** (`Trusted/Judge.lean`): is this a proof of exactly that statement, does
   it use only the permitted axioms, and do all proof checkers accept it?
6. **The answer is printed** (`Cli.lean`) and, if you asked for one, a [certificate](certificate.md)
   is written (`Certificate.lean`). `matchmark recheck` starts from it at step 4.

## The statement

This is what a verdict means, from [`Trusted/Claim.lean`](../Matchmark/Trusted/Claim.lean):

```lean
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ r, c.Allows r
  sameResult : ∀ r, c.Allows r →
    ∃ a b, run c.left r = some a ∧ run c.right r = some b ∧ c.Agree a b

def Claim.Different (c : Claim) : Prop :=
  ∃ r a b, c.Allows r ∧ run c.left r = some a ∧ run c.right r = some b ∧ ¬ c.Agree a b
```

`r` stands for the registers when the code is entered, and `Allows` for the conditions of the claim.
`run` is the processor model: it gives `some` result if the code runs to its end, and `none` if it
does something that the model does not cover. `Agree` compares the return address and the registers.

`someInput` is there because of a trap: with conditions that no input meets, "all inputs give the
same result" would be true for any two pieces of code.

## How long it takes

Between 5 and 20 seconds on a fast computer, longer on a small one. A recheck takes about 4 seconds.
The search stops after a minute, or after the time you give with `--seconds`.

## For programs

`--json` gives the same answer as a JSON object. The exit code is 0 for `equivalent`, 1 for
`different`, 2 for `unknown` or a rejected certificate and 3 for an error. So a script that only
looks for 0 can never take anything else for a yes.
