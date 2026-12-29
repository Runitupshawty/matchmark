---
title: Prove claims about pointers moved without a branch
milestone: 3
order: 137
status: open
needs: uneven-rounds
size: medium
touches: Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Apart.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Paths.lean, Tests/Apart.lean, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

A pointer can go on by the result of a comparison, as in `p += (c == '\\')`. Compilers also make such code of an `if`.
Then the pointer has one of two values on one and the same way, and the search does not know what the next load reads.
Code with such a step should get `equivalent` when both sides do the same.

## Done when

- This function, compiled with `-O0`, `-O1`, `-O2` and `-Os`, is `equivalent` for each two of them. It counts the
  characters of a text in UTF-8, where the first byte of a character says how many bytes it has. An example shows it.

  ```c
  int example(const unsigned char *text) {
      int count = 0, i = 0;
      while (i < 6) {
          unsigned char c = text[i];
          if (c < 0x80) i += 1;
          else if (c < 0xe0) i += 2;
          else i += 3;
          count++;
      }
      return count;
  }
  ```

- The same function with a mistake in one side is `different`.
- Code that is `equivalent` without this keeps its proofs, and they take the same time.
- The design says when one place in the code becomes two without a branch.

## Notes

With GCC 16.2.0 and `-O2`, `sltu` compares the byte with `0xdf`, and `add` adds the result to the index.

A place can become two at any instruction, as at a branch: in one of them the register holds 0, and in the other one
it holds 1. That is right if all other bits of the register are zero, which `Known` in
[Rows.lean](../Matchmark/Prove/Sat/Rows.lean) can say. The two then [stay
apart](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) like any others with different pointers.

The plan says at which instruction and for which register. As for the places that stay apart, a proof is right with any
choice, so nothing has to be proved about it.

Each such step makes up to twice as many places, until they meet again. So this is for numbers with two or three
values. [calculated-addresses](calculated-addresses.md) covers tables.
