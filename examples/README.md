# Examples

Truth is independently checked; today is the last recorded Matchmark answer.

Reproduce the independent evidence with `python3 examples/evidence.py` (requires the `z3-solver` Python package) and `python3 examples/exhaustive.py` (requires a C compiler; checks all 2^32 input values). Rebuild the instruction words with `python3 tools/examples.py rebuild` (requires the RISC-V cross compiler and objcopy).

Examples with unsupported instructions describe the equality of the code under ordinary execution; the current model cannot produce a verdict for them. The missing-return example has no verdict under the model.

| Example | Truth | Today | Description |
| --- | --- | --- | --- |
| [absolute](absolute/) | equivalent | unknown | Branch-free absolute value modulo 2^32. |
| [add-commutes](add-commutes/) | equivalent | unknown | Addition with swapped operands. |
| [and-commutes](and-commutes/) | equivalent | unknown | AND with swapped operands. |
| [assumed-equal](assumed-equal/) | equivalent | unknown | Addition with a fixed second input. |
| [assumed-nonnegative](assumed-nonnegative/) | equivalent | unknown | Shifts agree when the input is nonnegative. |
| [average](average/) | equivalent | unknown | Unsigned average without overflow. |
| [bit-count](bit-count/) | equivalent | unknown | Count set bits using parallel masks. |
| [byte-swap](byte-swap/) | equivalent | unknown | Reverse the four bytes of a word. |
| [c-optimization-levels](c-optimization-levels/) | equivalent | unknown | The same C function at two optimization levels. |
| [c-versus-assembly](c-versus-assembly/) | equivalent | unknown | Hand-written assembly against compiled C. |
| [clear-low-bit](clear-low-bit/) | equivalent | unknown | Clear the lowest set bit. |
| [compare-sign](compare-sign/) | different | unknown | Signed and unsigned comparisons differ. |
| [complement](complement/) | equivalent | unknown | Two ways to complement a word. |
| [double](double/) | equivalent | unknown | Double a word. |
| [isolate-low-bit](isolate-low-bit/) | equivalent | unknown | Isolate the lowest set bit. |
| [max-unsigned](max-unsigned/) | equivalent | unknown | Unsigned maximum using masks. |
| [min-signed](min-signed/) | equivalent | unknown | Signed minimum using masks. |
| [missing-ret](missing-ret/) | unknown | unknown | Neither instruction sequence returns in the model. |
| [negate](negate/) | equivalent | unknown | Two ways to negate a word. |
| [nonzero](nonzero/) | equivalent | unknown | Test whether a word is nonzero. |
| [off-by-one](off-by-one/) | different | unknown | One added versus two. |
| [or-commutes](or-commutes/) | equivalent | unknown | OR with swapped operands. |
| [overflow-average](overflow-average/) | different | unknown | Naive average loses a carry. |
| [register-clobber](register-clobber/) | different | unknown | The second version also overwrites saved register s0. |
| [round-power-two](round-power-two/) | equivalent | unknown | Round up to a power of two with wraparound. |
| [shift-amount](shift-amount/) | different | unknown | Different shift amounts. |
| [shift-sign](shift-sign/) | different | unknown | Arithmetic and logical right shifts differ for negative words. |
| [sign](sign/) | equivalent | unknown | Sign as -1, 0 or 1. |
| [signed-overflow](signed-overflow/) | different | unknown | An extra one only at the signed minimum. |
| [single-input](single-input/) | different | unknown | Only the smallest signed value sets the result. |
| [sub-order](sub-order/) | different | unknown | Subtraction is not commutative. |
| [unconstrained-equal](unconstrained-equal/) | different | unknown | Without the fixed-input assumption the additions differ. |
| [unsupported-branch](unsupported-branch/) | equivalent | unknown | Identical branches, outside the current model. |
| [unsupported-load](unsupported-load/) | equivalent | unknown | Identical loads, outside the current model. |
| [unsupported-multiply](unsupported-multiply/) | equivalent | unknown | Identical multiplication instructions, outside the current model. |
| [wrong-mask](wrong-mask/) | different | unknown | Clearing a bit is not isolating it. |
| [xor-commutes](xor-commutes/) | equivalent | unknown | XOR with swapped operands. |
| [zero](zero/) | equivalent | unknown | Test whether a word is zero. |
