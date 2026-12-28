---
title: Suggest a condition under which two versions agree
milestone: 5
order: 92
status: open
needs:
size: medium
touches: Matchmark/Suggest.lean, Matchmark/Cli.lean, Tests, docs/claim-file.md
check: tools/check.sh
---

## Goal

Two versions often differ only for inputs that nobody passes, such as a character code above 255. `different` shows one
of these inputs. The user then has to guess a condition that leaves all of them out, and ask again. Matchmark should
find such a condition and prove that both versions agree under it.

## Done when

- `matchmark compare CLAIM --suggest FILE` looks for one more condition after the answer `different`. If both sides are
  `equivalent` with it, the claim with this condition is written to `FILE`.
- The answer to the question itself stays: `different`, its input and exit code 1. Below it stand the condition and the
  file, for example `With the condition a0 below 256 both do the same: FILE`.
- The condition is `below` for one register, with the largest number that works: some input with exactly this number in
  the register shows a difference. If several registers have such a condition, it is the one with the largest number.
- If no such condition leads to a proof in the time given with `--seconds`, the answer says so, and there is no file.
- A test has two versions of a function with an `unsigned char` argument and gets `below 256`. In another one the
  sides differ for every input, and nothing is suggested.
- `docs/claim-file.md` describes the option. It says that somebody has to check that callers meet the condition.

## Notes

The trial runs find the number: the smallest value of one register for which some run differs, while the other
registers take all kinds of values. `simplify` in `Matchmark/Prove/Search.lean` makes inputs small in a similar way.

The second question goes the same way as the first, with `judged` in `Cli.lean`, so a suggestion has a checked proof.
`Cli.lean` is trusted and needs an independent reading, so it gets as few lines as possible.

PATE, which compares binaries before and after a patch, also [calculates such a condition][pate].

[pate]: https://github.com/GaloisInc/pate/blob/284879d8bb3865e0f96e430995b944af2fbf21a0/docs/user-manual/terminal-ui.tex
