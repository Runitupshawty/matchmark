---
name: extend-the-proof-search
description: "Use when teaching equivalence proof search a new instruction, solver-saving fact, or way through code."
---

# Extend the proof search

Read [Proofs from a SAT solver](../../../../../docs/how-it-works.md#proofs-from-a-sat-solver) for the design.

## 1. Choose where the change belongs

| Change | Definition | Proof | Tests |
|---|---|---|---|
| Calculation instruction | `opRows`, `opSize`, `opFamilies` in [Operations.lean](../../../Sat/Operations.lean); add its file to `files` in [Library.lean](../../../Library.lean) | `length_opRows`, `opFamilies_hold` | [Plan.lean](../../../../../Tests/Plan.lean), [Equivalent.lean](../../../../../Tests/Equivalent.lean) |
| Arm calculation | `translate` in [Arm.lean](../../../Sat/Arm.lean) | `translate_like` | [ArmEquivalent.lean](../../../../../Tests/ArmEquivalent.lean) |
| Arm code as RISC-V code | `part` and `test` in [ArmImage.lean](../../../ArmImage.lean) | `returns_of_image` | [ArmImage.lean](../../../../../Tests/ArmImage.lean) |
| Result without clauses | `short` in [Step.lean](../../../Sat/Step.lean) | `short_holds` | [Step.lean](../../../../../Tests/Step.lean) |
| Known bit | `Known` in [Rows.lean](../../../Sat/Rows.lean) | `Known.Holds.allFalse` | [Step.lean](../../../../../Tests/Step.lean) |
| Reused comparison or choice | `Paths.equal`, `Paths.choose` in [Place.lean](../../../Sat/Place.lean) | `Paths.equal_holds`, `Paths.choose_holds` | [Place.lean](../../../../../Tests/Place.lean) |
| Another path | `Paths.along` in [Paths.lean](../../../Sat/Paths.lean) | `Paths.along_fits` | [Paths.lean](../../../../../Tests/Paths.lean) |
| What code may do with a cell of memory | `layout` in [Memory.lean](../../../Sat/Memory.lean) | `layout_holds` | [Cells.lean](../../../../../Tests/Cells.lean) |
| Loads and stores in a table | `Paths.lookup` in [Lookup.lean](../../../Sat/Lookup.lean) | `Paths.lookup_holds` | [Tables.lean](../../../../../Tests/Tables.lean) |
| Loop plan and list of cells | [Plan.lean](../../../Sat/Plan.lean) | no proof there | [Plan.lean](../../../../../Tests/Plan.lean) |
| Order in which places are followed | `turns` in [Turns.lean](../../../Sat/Turns.lean) | no proof there | [Turns.lean](../../../../../Tests/Turns.lean) |
| Results that make two places | `bit?` in [Paths.lean](../../../Sat/Paths.lean) | `bit_holds` | [Paths.lean](../../../../../Tests/Paths.lean), [Apart.lean](../../../../../Tests/Apart.lean) |
| Places that do not become one | `Trace.hints` in [Apart.lean](../../../Sat/Apart.lean) | no proof there | [Apart.lean](../../../../../Tests/Apart.lean) |
| Solver question | [Solve.lean](../../../Sat/Solve.lean) | no proof there | [Equivalent.lean](../../../../../Tests/Equivalent.lean) |
| Code with calls | `Two.next`, `Two.call` and `walk` in [CallRun.lean](../../../Sat/CallRun.lean), [CallEvent.lean](../../../Sat/CallEvent.lean) and [CallWalk.lean](../../../Sat/CallWalk.lean); the reasons in `look` in [CallLook.lean](../../../CallLook.lean) | `Two.next_holds`, `Two.call_holds`, `walk_keeps`, `walk_shows` | [CallEquivalent.lean](../../../../../Tests/CallEquivalent.lean) |
| Branches in code with calls | `Two.fork` in [CallWays.lean](../../../Sat/CallWays.lean) and `Two.branch` in [CallWalk.lean](../../../Sat/CallWalk.lean); the plan in `look` in [CallLook.lean](../../../CallLook.lean) | `Two.fork_keeps`, `Two.fork_shows` | [CallEquivalent.lean](../../../../../Tests/CallEquivalent.lean) |
| Memory at a call | `Two.spot`, `Two.needs` and `Two.after` in [CallMemory.lean](../../../Sat/CallMemory.lean) | `Two.spots_holds`, `Two.needs_holds`, `Parts.after_holds` | [CallEquivalent.lean](../../../../../Tests/CallEquivalent.lean) |
| Proof term | `load_steps` in [Load.lean](../../../Sat/Load.lean) | check its generated term | [Equivalent.lean](../../../../../Tests/Equivalent.lean) |

## 2. Ask the solver first

Export a claim, add the proposed fact as clauses by hand, and run `cadical` with a time limit:

```sh
lake env lean --run tools/clauses.lean CLAIM.json OUT.cnf
```

A fast answer where the original timed out is evidence that a proof may be worthwhile; no answer can end the experiment. The `c variable` comments map each DIMACS number to a row and bit; a negative number means zero. [Rows.lean](../../../Sat/Rows.lean) explains internal row and bit numbers. See [bounded-results](../../../../../tasks/bounded-results.md) for an example.

## 3. Keep kernel evaluation small

- Use structural recursion on lists or numbers; avoid well-founded and partial recursion, arrays, hash maps and strings in evaluated definitions.
- Evaluate a value before reusing it, as `ready` in [Index.lean](../../../Sat/Index.lean) does.
- Match pairs and structures to pass their parts on; repeated projections accumulate.
- Use an `Index` for lookup rather than a long list.
- Read [Resolution.lean](../../../Sat/Resolution.lean) and [Load.lean](../../../Sat/Load.lean) before changing proof evaluation: numbers are fast, step numbers distinguish derived clauses, and a tree of steps avoids deep nesting.
- Keep the proofs of lemmas short as well: every checker goes through all lemmas behind a proof again for every claim. `omega` and `bv_omega` with several variables and `2 ^ 32` are slow to check; a few steps with small lemmas are fast.
- State a lemma about many places or a large number as a theorem of its own for a variable `n`, and apply it to the number, as `value_eq` in [Total.lean](../../../Sat/Total.lean) does. With the number inside the proof, some checkers go through the places one by one.

## 4. Test the result

- Prove a new equivalent pair and try a neighbouring pair that differs.
- Run `python3 tools/examples.py check` and representative `tools/pairs.py run --only ... --jobs 1` cases.
- Save the old built program and run it side by side with the new one on the same claims; `tools/pairs.py` accepts `--command`.
- Update [how it works](../../../../../docs/how-it-works.md), [roadmap](../../../../../docs/roadmap.md) and an affected example.

## If lemmas fail during comparison but `lake build` passed

Files in `Library.lean` are compiled again outside the repository options. Give variables explicit types, add new files to `files`, and run a full `matchmark compare --fresh`.

## If `decide` tries every 32-bit number

State an equivalent condition that does not enumerate them; see `apart_iff` in [Memory.lean](../../../Memory.lean).

## If a proof about a pair runs out of time

Split the match, name its equation with `rename_i`, and rewrite with it.
