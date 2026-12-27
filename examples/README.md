# Examples

Pairs of small programs for which the right answer is known. **Truth** is that answer, and
`expected.json` in each folder says how it was found out. **Today** is what Matchmark answers now.
`tools/examples.py record` writes this table.

`python3 examples/evidence.py` finds the truth again with the SMT solver Z3 (needs the Python
package `z3-solver`), and `python3 examples/exhaustive.py` tries all 2^32 inputs for the programs
that have only one (needs a C compiler). `python3 tools/examples.py rebuild` builds the machine code
from the sources again.

Some examples use instructions that the model does not cover yet. Their truth is what a real
processor does.

| Example | Truth | Today | What it is |
|---|---|---|---|
| [absolute](absolute/) | equivalent | equivalent | Branch-free absolute value modulo 2^32. |
| [absolute-branch](absolute-branch/) | equivalent | equivalent | Absolute value with a branch against one without. |
| [add-commutes](add-commutes/) | equivalent | equivalent | Addition with swapped operands. |
| [and-commutes](and-commutes/) | equivalent | equivalent | AND with swapped operands. |
| [assumed-equal](assumed-equal/) | equivalent | equivalent | Addition with a fixed second input. |
| [assumed-nonnegative](assumed-nonnegative/) | equivalent | equivalent | Shifts agree when the input is nonnegative. |
| [average](average/) | equivalent | equivalent | Unsigned average without overflow. |
| [bit-count](bit-count/) | equivalent | equivalent | Count set bits using parallel masks. |
| [bit-count-loop](bit-count-loop/) | equivalent | equivalent | Count set bits one by one in a loop against parallel masks. |
| [branch-boundary](branch-boundary/) | different | different | A strict comparison against one that includes equality. |
| [byte-swap](byte-swap/) | equivalent | equivalent | Reverse the four bytes of a word. |
| [c-optimization-levels](c-optimization-levels/) | equivalent | equivalent | Counting one bits in C at two optimization levels. |
| [c-versus-assembly](c-versus-assembly/) | equivalent | equivalent | Hand-written assembly against compiled C. |
| [clear-low-bit](clear-low-bit/) | equivalent | equivalent | Clear the lowest set bit. |
| [compare-sign](compare-sign/) | different | different | Signed and unsigned comparisons differ. |
| [complement](complement/) | equivalent | equivalent | Two ways to complement a word. |
| [crc32-loop](crc32-loop/) | equivalent | equivalent | CRC-32 of four bytes, bit by bit in a loop against the same without a loop. |
| [distance](distance/) | equivalent | equivalent | Distance between two numbers, with the two parts of the if in the other order. |
| [double](double/) | equivalent | equivalent | Double a word. |
| [early-return](early-return/) | equivalent | equivalent | Limit a number to 255, with a return for each case against a single one. |
| [isolate-low-bit](isolate-low-bit/) | equivalent | equivalent | Isolate the lowest set bit. |
| [last-round](last-round/) | different | different | Count set bits with 32 rounds against 31 rounds. |
| [leading-zeros](leading-zeros/) | equivalent | equivalent | Count leading zeros in a loop that ends early against five steps of a binary search. |
| [max-unsigned](max-unsigned/) | equivalent | equivalent | Unsigned maximum using masks. |
| [min-signed](min-signed/) | equivalent | equivalent | Signed minimum using masks. |
| [missing-ret](missing-ret/) | unknown | unknown | Neither instruction sequence returns in the model. |
| [negate](negate/) | equivalent | equivalent | Two ways to negate a word. |
| [nonzero](nonzero/) | equivalent | equivalent | Test whether a word is nonzero. |
| [off-by-one](off-by-one/) | different | different | One added versus two. |
| [or-commutes](or-commutes/) | equivalent | equivalent | OR with swapped operands. |
| [overflow-average](overflow-average/) | different | different | Naive average loses a carry. |
| [register-clobber](register-clobber/) | different | different | The second version also overwrites saved register s0. |
| [round-power-two](round-power-two/) | equivalent | equivalent | Round up to a power of two with wraparound. |
| [same-branch](same-branch/) | equivalent | equivalent | Add one unless the number is zero, with the same branch on both sides. |
| [shift-amount](shift-amount/) | different | different | Different shift amounts. |
| [shift-sign](shift-sign/) | different | different | Arithmetic and logical right shifts differ for negative words. |
| [sign](sign/) | equivalent | equivalent | Sign as -1, 0 or 1. |
| [signed-overflow](signed-overflow/) | different | different | An extra one only at the signed minimum. |
| [single-input](single-input/) | different | different | Only the smallest signed value sets the result. |
| [sub-order](sub-order/) | different | different | Subtraction is not commutative. |
| [unconstrained-equal](unconstrained-equal/) | different | different | Without the fixed-input assumption the additions differ. |
| [unsupported-load](unsupported-load/) | equivalent | unknown | Identical loads, with no memory region in the claim. |
| [unsupported-multiply](unsupported-multiply/) | equivalent | unknown | Identical multiplication instructions, for a processor that does not have them. |
| [wrong-mask](wrong-mask/) | different | different | Clearing a bit is not isolating it. |
| [xor-commutes](xor-commutes/) | equivalent | equivalent | XOR with swapped operands. |
| [zero](zero/) | equivalent | equivalent | Test whether a word is zero. |
