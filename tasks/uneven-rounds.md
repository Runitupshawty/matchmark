---
title: Prove claims about loops that read a different amount each round
milestone: 3
order: 136
status: done
needs: loops-by-rounds
size: medium
touches: Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Plan.lean, Matchmark/Prove/Sat/Turns.lean, Matchmark/Prove/Sat/Apart.lean, Tests/Apart.lean, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

A loop over a string with escape signs goes on by one byte in some rounds and by two in others. So at the start of a
round the pointer can have one of several values, and each is a register's first value plus a constant. Where the ways
through the loop [meet](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches), the pointer gets a new
row, and the search no longer knows it. Code with such a loop should get `equivalent` when both sides do the same.

## Done when

- This function, compiled with `-O1`, `-O2` and `-Os`, is `equivalent` for each two of them. It counts the characters
  between quotes in five bytes, and a backslash takes the next one along. An example shows it.

  ```c
  int example(const char *text) {
      int inside = 0, count = 0;
      for (int i = 0; i < 5; i++) {
          char c = text[i];
          if (!inside) { if (c == '"') inside = 1; continue; }
          if (inside == 2) { inside = 1; count++; continue; }
          if (c == '\\') { inside = 2; continue; }
          if (c == '"') { inside = 0; continue; }
          count++;
      }
      return count;
  }
  ```

- The same function with a mistake in one side is `different`.
- Code that is `equivalent` without this keeps its proofs, and they take the same time.
- The design says when two places at the same instruction stay apart, and in which order they are followed.

## Notes

With GCC 16.2.0, `-O2` makes code whose pointer goes on by one or by two bytes, and `-O1` and `-Os` make code that
goes on by one byte each round.

Two places at the same instruction may stay two: `Paths.put` joins them only to save work. If they stay apart while
their pointers differ, each has an address that the search knows. There are at most as many of them as the pointer has
values. The place with the smaller pointer comes first, or the same rounds are followed again and again.

The plan says which register or cell to look at, as it says how many steps to follow. Whether two places are joined
changes nothing in what is true, so such a hint needs no proof of its own.

Not covered: a pointer that goes on by a number calculated without a branch, as in `p += (c == '\\')`. Its address is
like that of a table lookup, which [calculated-addresses](calculated-addresses.md) covers.
