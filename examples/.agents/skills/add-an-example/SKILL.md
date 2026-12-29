---
name: add-an-example
description: Use when adding or changing a Matchmark example and independently checking its expected answer.
---

# Add or change an example

## 1. Choose one thing to show

- Write one sentence for `description`; check [the table](../../../README.md) for duplication.
- For `different`, choose code that usually agrees but differs on a missed case such as overflow, the smallest number or a shift by 32.
- For `equivalent`, choose two ways that look different.
- Make both sides return, and name the example for its subject. Armv6-M names start with `arm-`.
- Copy the closest existing example as a starting point.

## 2. Make the files

| File | Contents |
|---|---|
| `left.s`, `right.s` | The two assembler sources, or `left.c`, `right.c` for compiled code. |
| `build.json` | How the sources are built. |
| `claim.json` | Assembled words, processor, assumptions and compared registers. |
| `expected.json` | `truth`, `answer`, `description` and independent `evidence`. |
| `README.md` | What it shows, the code's source and licence, how it was built, and what is compared. |

- Let only registers used as scratch differ.
- For Arm, assume `lr` is odd; use `compareFlags` only when the example concerns flags.
- For code with calls, write a claim of format 3 with one piece on each side. `rebuild` links it to the `at` of the
  piece, with each named function at its address on that side.
- Run `python3 tools/examples.py rebuild`; it prints the assembled words only when they differ from the claim.
- Copy those words into `claim.json` and run `rebuild` again.

## 3. Establish truth independently

- Run `python3 examples/evidence.py <name>`; its Z3 result is evidence independent of Matchmark. For code with calls
  it runs both sides with a few inputs and answers first. If they do the same, Z3 compares them for all inputs and
  answers; this covers code without branches in which no function gets memory.
- For RV32I with one input, also run `python3 examples/exhaustive.py <name>`.
- Run `python3 tools/examples.py record` to update `answer` and the table.
- Keep `unknown` if that is Matchmark's answer; it can show missing support.

## If a check says `WRONG VERDICT`

Find whether the evidence or Matchmark is wrong first. If Matchmark is wrong, follow [SECURITY.md](../../../../SECURITY.md).

## If an answer is slow

An answer over about 40 seconds on a fast computer can exceed GitHub's 120-second limit on a busy run.

For an `unknown` that costs much time or memory, give `expected.json` a `seconds` field: the check then searches only
that long. Say so in the example's `README.md`, with the reason.

## If the example table conflicts

`tools/examples.py record` writes all of `examples/README.md`; take either side and record again.

## If the evidence script does not know an instruction

Teach it from the processor manual, with a test. Do not copy the model.
