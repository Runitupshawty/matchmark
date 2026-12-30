# Examples

Pairs of small programs for which the right answer is known. **Truth** is that answer, and
`expected.json` in each folder says how it was found out. **Answer** is what Matchmark answers.
`tools/examples.py record` writes it to that file and to this table.

`python3 examples/evidence.py` finds the truth again with the SMT solver Z3 (needs the Python
package `z3-solver`), and `python3 examples/exhaustive.py` tries all 2^32 inputs for the programs
that have only one, and all buffers of `crc32-table` (needs a C compiler). For code with calls, `evidence.py` runs both
sides with a few inputs and answers of the called functions until they differ. `python3 tools/examples.py rebuild` builds
the machine code from the sources again (needs riscv64-elf-gcc, -ld and -objcopy, and arm-none-eabi-as and -objcopy).

RV32I is 32-bit RISC-V without extensions. RV32IC also has the 16-bit instructions (the C extension), and RV32IM the
ones that multiply and divide (the M extension). Armv6-M is the instruction set of the Cortex-M0 and M0+.

Some examples use instructions that the model does not cover. Their truth is what a real processor does.

| Example | Processor | Truth | Answer | What it is |
|---|---|---|---|---|
| [absolute](absolute/) | RV32I | equivalent | equivalent | Branch-free absolute value modulo 2^32. |
| [absolute-branch](absolute-branch/) | RV32I | equivalent | equivalent | Absolute value with a branch against one without. |
| [add-commutes](add-commutes/) | RV32I | equivalent | equivalent | Addition with swapped operands. |
| [and-commutes](and-commutes/) | RV32I | equivalent | equivalent | AND with swapped operands. |
| [arm-absolute-branch](arm-absolute-branch/) | Armv6-M | equivalent | equivalent | Absolute value with a branch against one without. |
| [arm-add-64](arm-add-64/) | Armv6-M | equivalent | equivalent | Two 64-bit numbers added into `r1:r0`, in either order of the inputs. |
| [arm-add-commutes](arm-add-commutes/) | Armv6-M | equivalent | equivalent | Addition produces the same value and flags when its inputs are swapped. |
| [arm-average](arm-average/) | Armv6-M | different | different | The direct sum can overflow before the shift, unlike the split calculation. |
| [arm-average-in-range](arm-average-in-range/) | Armv6-M | equivalent | equivalent | When both inputs are below 2^31 their sum cannot overflow; the split calculation keeps the odd-bit carry. |
| [arm-borrow-lr](arm-borrow-lr/) | Armv6-M | equivalent | equivalent | Code that keeps the return address in r8 while it uses lr for a sum returns to the same place with the same sum. |
| [arm-byte-sum-unrolled](arm-byte-sum-unrolled/) | Armv6-M | equivalent | equivalent | The sum of the four bytes of a word, in a loop of four rounds and without a loop. |
| [arm-clear](arm-clear/) | Armv6-M | equivalent | equivalent | Subtracting a value from itself and loading zero both clear r0; flags are not compared. |
| [arm-clear-flags](arm-clear-flags/) | Armv6-M | different | different | Both clear r0, but subtraction sets carry while the immediate move preserves it. |
| [arm-compare-negative](arm-compare-negative/) | Armv6-M | different | different | Comparing a number differs from adding its negative in the carry or overflow flag. |
| [arm-compare-subtract](arm-compare-subtract/) | Armv6-M | equivalent | equivalent | Comparison sets the same flags as subtraction. |
| [arm-double](arm-double/) | Armv6-M | different | different | Doubling by addition and by shifting differs in the overflow flag. |
| [arm-larger](arm-larger/) | Armv6-M | different | different | The larger of two numbers, by a branch for signed and by a branch for unsigned numbers. |
| [arm-larger-swapped](arm-larger-swapped/) | Armv6-M | equivalent | equivalent | The larger of two signed numbers, by `bge` and, with the comparison the other way round, by `blt`. |
| [arm-lost-carry](arm-lost-carry/) | Armv6-M | different | different | Both add three, but the last addition can report a different carry or signed overflow. |
| [arm-low-byte](arm-low-byte/) | Armv6-M | equivalent | equivalent | Masking to a byte matches moving it to the top and shifting it back. |
| [arm-merge-under-mask](arm-merge-under-mask/) | Armv6-M | equivalent | equivalent | Two bitwise expressions merge bits from a second number under a mask. |
| [arm-merge-unmasked](arm-merge-unmasked/) | Armv6-M | different | different | Without the second mask, bits of the second number from outside the mask get into the result. |
| [arm-negate](arm-negate/) | Armv6-M | equivalent | equivalent | Negation agrees with complement plus one, including the flags. |
| [arm-reverse-bits](arm-reverse-bits/) | Armv6-M | equivalent | equivalent | reverse32 from the RP2040 boot ROM, which loads two constants from behind its code, reverses the bits of r0 as code that swaps single bits, pairs and groups of four and then reverses the bytes. |
| [arm-rotate](arm-rotate/) | Armv6-M | equivalent | equivalent | Rotation by at most 32. |
| [arm-rotate-any-amount](arm-rotate-any-amount/) | Armv6-M | different | different | Rotation differs. |
| [arm-shift-amount](arm-shift-amount/) | Armv6-M | different | different | Arm uses the low eight bits of the shift amount, so masking it to five bits changes some results. |
| [arm-sign-mask](arm-sign-mask/) | Armv6-M | equivalent | equivalent | Arithmetic shift makes the same sign mask as a logical shift and negation. |
| [arm-subtract-zero](arm-subtract-zero/) | Armv6-M | different | different | Subtracting a number differs in flags from adding its negation. |
| [arm-swap-signed-halfword](arm-swap-signed-halfword/) | Armv6-M | equivalent | equivalent | Reversing a signed halfword matches reversing the whole word and shifting it down with its sign. |
| [arm-two-shifts](arm-two-shifts/) | Armv6-M | equivalent | equivalent | Two shifts by eight have the same result and carry as one shift by sixteen. |
| [arm-xor-from-sums](arm-xor-from-sums/) | Armv6-M | equivalent | equivalent | Both arithmetic expressions calculate the exclusive-or of the inputs. |
| [assumed-equal](assumed-equal/) | RV32I | equivalent | equivalent | Addition with a fixed second input. |
| [assumed-nonnegative](assumed-nonnegative/) | RV32I | equivalent | equivalent | Shifts agree when the input is nonnegative. |
| [average](average/) | RV32I | equivalent | equivalent | Unsigned average without overflow. |
| [bit-count](bit-count/) | RV32I | equivalent | equivalent | Count set bits using parallel masks. |
| [bit-count-loop](bit-count-loop/) | RV32I | equivalent | equivalent | Count set bits one by one in a loop against parallel masks. |
| [branch-boundary](branch-boundary/) | RV32I | different | different | A strict comparison against one that includes equality. |
| [byte-argument](byte-argument/) | RV32I | equivalent | equivalent | A function of a byte, with and without a mask that the calling convention makes unnecessary. |
| [byte-swap](byte-swap/) | RV32I | equivalent | equivalent | Reverse the four bytes of a word. |
| [c-optimization-levels](c-optimization-levels/) | RV32I | equivalent | equivalent | Counting one bits in C at two optimization levels. |
| [c-versus-assembly](c-versus-assembly/) | RV32I | equivalent | equivalent | Hand-written assembly against compiled C. |
| [c-without-optimization](c-without-optimization/) | RV32I | equivalent | equivalent | The same C function with its variables on the stack, and optimized. |
| [call-as-a-jump](call-as-a-jump/) | RV32I | equivalent | equivalent | A call and a return, against a jump to the called function, which returns to the caller itself. |
| [call-too-many](call-too-many/) | RV32I | different | different | A call too many: one call of `g` and its answer doubled, against two calls added. |
| [calls-in-a-loop](calls-in-a-loop/) | RV32I | equivalent | equivalent | A loop that calls a function until it answers something else than 0, at most ten times, compiled with `-O0` and with `-O2`. |
| [calls-in-a-loop-wrong](calls-in-a-loop-wrong/) | RV32I | different | different | The loop of `calls-in-a-loop` with at most ten calls and with at most nine. |
| [calls-optimization-levels](calls-optimization-levels/) | RV32I | equivalent | equivalent | Three calls compiled with `-O0` and with `-O2`: numbers in the stack frame, or in `s0` and `s1`. |
| [calls-with-memory](calls-with-memory/) | RV32I | equivalent | equivalent | A call that gets the address of a variable in the stack frame and memory from the caller, compiled with `-O0` and with `-O2`. |
| [clear-low-bit](clear-low-bit/) | RV32I | equivalent | equivalent | Clear the lowest set bit. |
| [clear-nine-of-ten](clear-nine-of-ten/) | RV32I | different | different | One side sets ten words of memory to zero, the other one only nine. |
| [clear-ten-words](clear-ten-words/) | RV32I | equivalent | equivalent | Ten words of memory set to zero from the first to the last, and from the last to the first. |
| [compare-sign](compare-sign/) | RV32I | different | different | Signed and unsigned comparisons differ. |
| [complement](complement/) | RV32I | equivalent | equivalent | Two ways to complement a word. |
| [compressed-bit-count](compressed-bit-count/) | RV32IC | equivalent | equivalent | Count the one bits of a byte in a loop, with 32-bit instructions only and with 16-bit ones where they exist. |
| [compressed-stale-branch](compressed-stale-branch/) | RV32IC | different | different | An instruction was shortened to 16 bits, but the branch over it still skips four bytes. |
| [copy-bytes-and-words](copy-bytes-and-words/) | RV32I | equivalent | equivalent | 16 bytes copied one by one, and as four words. |
| [copy-forward-and-backward](copy-forward-and-backward/) | RV32I | equivalent | equivalent | Ten words copied from the first to the last, and from the last to the first. |
| [copy-four-words](copy-four-words/) | RV32I | equivalent | equivalent | Four words copied one after another, and all loaded before the first is stored. |
| [copy-overlapping](copy-overlapping/) | RV32I | different | different | The same two ways to copy four words, but the two places may overlap. |
| [copy-until-byte](copy-until-byte/) | RV32I | different | different | A copy that ends after a given byte, with an argument that is cut to a byte on one side only. |
| [count-characters](count-characters/) | RV32I | equivalent | equivalent | Characters of a text in UTF-8 in six bytes: GCC's `-O1` and `-O2` code adds the result of a comparison to the index. |
| [count-characters-limit](count-characters-limit/) | RV32I | different | different | The count of `count-characters`, but one side takes `0xe0` for the first of two bytes, and not of three. |
| [count-quoted](count-quoted/) | RV32I | equivalent | equivalent | Characters between quotes in five bytes, where a backslash takes the next one along: GCC's `-O2` code goes on by one byte or by two, and its `-O1` code by one. |
| [count-quoted-escape](count-quoted-escape/) | RV32I | different | different | The count of `count-quoted`, but on one side a quote behind a backslash ends the string. |
| [crc32-loop](crc32-loop/) | RV32I | equivalent | equivalent | CRC-32 of four bytes, bit by bit in a loop against the same without a loop. |
| [crc32-table](crc32-table/) | RV32I | equivalent | equivalent | CRC-32 of up to four bytes, bit by bit against one lookup per byte in a table of 256 words. |
| [crc32-table-wrong](crc32-table-wrong/) | RV32I | different | different | `crc32-table` with one wrong word among the 256 of the table. |
| [digit-range](digit-range/) | RV32I | different | different | A bug in a C library: a test for the digits 1 to 9 that also accepts every smaller character. |
| [distance](distance/) | RV32I | equivalent | equivalent | Distance between two numbers, with the two parts of the if in the other order. |
| [divide-by-two](divide-by-two/) | RV32IM | equivalent | unknown | Signed division by two agrees with a corrected arithmetic shift. |
| [divide-by-two-shift](divide-by-two-shift/) | RV32IM | different | different | Signed division and arithmetic shift differ on negative odd numbers. |
| [double](double/) | RV32I | equivalent | equivalent | Double a word. |
| [early-return](early-return/) | RV32I | equivalent | equivalent | Limit a number to 255, with a return for each case against a single one. |
| [first-zero-word](first-zero-word/) | RV32I | equivalent | equivalent | How many of ten words in memory come before the first zero, with one end of the loop and with two. |
| [float-compare](float-compare/) | RV32I | equivalent | equivalent | Comparing two floating-point numbers with integer instructions, at two optimization levels. |
| [float-compare-nan](float-compare-nan/) | RV32I | different | different | Two comparisons of floating-point numbers that differ only when one of them is not a number (NaN). |
| [isolate-low-bit](isolate-low-bit/) | RV32I | equivalent | equivalent | Isolate the lowest set bit. |
| [largest-byte](largest-byte/) | RV32I | equivalent | equivalent | The largest of five bytes: GCC's `-O1` code goes back to the start of the loop from two places, and its `-O2` code from one. |
| [last-round](last-round/) | RV32I | different | different | Count set bits with 32 rounds against 31 rounds. |
| [leading-zeros](leading-zeros/) | RV32I | equivalent | equivalent | Count leading zeros in a loop that ends early against five steps of a binary search. |
| [loops-behind-a-check](loops-behind-a-check/) | RV32I | equivalent | equivalent | A sum of any number of words from C, at `-O1` and `-O2`, where no words skip the loop. |
| [loops-in-step](loops-in-step/) | RV32I | equivalent | equivalent | Sum words with a counter against a moving pointer, for any number of words. |
| [loops-in-step-sub](loops-in-step-sub/) | RV32I | different | different | Sum words against subtracting them, with loops that can run for any number of words. |
| [loops-two-to-one](loops-two-to-one/) | RV32I | equivalent | equivalent | Sum words one in a round against two in a round, for any even number of words. |
| [magic-number](magic-number/) | RV32I | equivalent | equivalent | The mark at the start of an ELF file, compared byte by byte and as one word. |
| [magic-number-reversed](magic-number-reversed/) | RV32I | different | different | The same mark as one word with its bytes in the wrong order: different for two of 2^32 headers. |
| [max-unsigned](max-unsigned/) | RV32I | equivalent | equivalent | Unsigned maximum using masks. |
| [min-signed](min-signed/) | RV32I | equivalent | equivalent | Signed minimum using masks. |
| [missing-ret](missing-ret/) | RV32I | unknown | unknown | Neither instruction sequence returns in the model. |
| [multiple-of-four](multiple-of-four/) | RV32I | equivalent | equivalent | The lowest two bits of a multiple of 4. |
| [negate](negate/) | RV32I | equivalent | equivalent | Two ways to negate a word. |
| [negatives-to-zero](negatives-to-zero/) | RV32I | equivalent | equivalent | A C loop that writes 0 over negative words, at `-O1` and `-O2`, with a branch and a store in each loop. |
| [nonzero](nonzero/) | RV32I | equivalent | equivalent | Test whether a word is nonzero. |
| [off-by-one](off-by-one/) | RV32I | different | different | One added versus two. |
| [or-commutes](or-commutes/) | RV32I | equivalent | equivalent | OR with swapped operands. |
| [overflow-average](overflow-average/) | RV32I | different | different | Naive average loses a carry. |
| [read-before-call](read-before-call/) | RV32I | different | different | A word in memory read before a call that can change it, instead of after the call. |
| [register-clobber](register-clobber/) | RV32I | different | different | The second version also overwrites saved register s0. |
| [reverse-four-words](reverse-four-words/) | RV32I | equivalent | equivalent | A C function that copies four words in reverse order, with its variables on the stack, and optimized. |
| [round-power-two](round-power-two/) | RV32I | equivalent | equivalent | Round up to a power of two with wraparound. |
| [same-branch](same-branch/) | RV32I | equivalent | equivalent | Add one unless the number is zero, with the same branch on both sides. |
| [shift-amount](shift-amount/) | RV32I | different | different | Different shift amounts. |
| [shift-sign](shift-sign/) | RV32I | different | different | Arithmetic and logical right shifts differ for negative words. |
| [sign](sign/) | RV32I | equivalent | equivalent | Sign as -1, 0 or 1. |
| [signed-byte-argument](signed-byte-argument/) | RV32I | equivalent | equivalent | A function of a signed byte, with and without the sign extension that the calling convention makes unnecessary. |
| [signed-overflow](signed-overflow/) | RV32I | different | different | An extra one only at the signed minimum. |
| [single-input](single-input/) | RV32I | different | different | Only the smallest signed value sets the result. |
| [squares-table](squares-table/) | RV32I | equivalent | equivalent | A table of the squares of 0 to 15 against the square calculated with shifts and adds. |
| [squares-table-wrong](squares-table-wrong/) | RV32I | different | different | A table of the squares of 0 to 15 with 122 in place of 121, against the calculated square. |
| [store-then-load](store-then-load/) | RV32I | equivalent | equivalent | A C function that stores to one of 16 words and loads one, and a version that loads first. |
| [stores-in-other-order](stores-in-other-order/) | RV32I | different | different | Two stores in the other order, to addresses that may be the same. |
| [sub-order](sub-order/) | RV32I | different | different | Subtraction is not commutative. |
| [sum-forward-and-backward](sum-forward-and-backward/) | RV32I | equivalent | equivalent | The sum of ten words in memory, from the first to the last and from the last to the first. |
| [sum-forward-backward](sum-forward-backward/) | RV32I | equivalent | equivalent | The sum of any number of words, from the first to the last and from the last to the first. |
| [sum-nine-of-ten](sum-nine-of-ten/) | RV32I | different | different | One side adds up ten words of memory, the other one leaves out the last. |
| [sum-ten-words](sum-ten-words/) | RV32I | equivalent | equivalent | The sum of ten words in memory, by index and by pointer. |
| [table-given-numbers](table-given-numbers/) | RV32I | different | different | A table of four words that holds 0, 1, 2 and 4 against the index itself: the last word is one too large. |
| [table-lookup](table-lookup/) | RV32I | equivalent | equivalent | One of 16 words in a table, with its address calculated in two ways. |
| [table-wrong-element](table-wrong-element/) | RV32I | different | different | One side reads the element of a table of 16 words behind the one that the other side reads. |
| [unconstrained-equal](unconstrained-equal/) | RV32I | different | different | Without the fixed-input assumption the additions differ. |
| [unsupported-load](unsupported-load/) | RV32I | equivalent | unknown | Identical loads, with no memory region in the claim. |
| [unsupported-multiply](unsupported-multiply/) | RV32I | equivalent | unknown | Identical multiplication instructions, for a processor that does not have them. |
| [word-from-bytes](word-from-bytes/) | RV32I | equivalent | equivalent | A word put together from its four bytes, and one load. |
| [wrong-mask](wrong-mask/) | RV32I | different | different | Clearing a bit is not isolating it. |
| [wrong-optimization](wrong-optimization/) | RV32I | different | different | A bug in a compiler: a choice between three values before and after a wrong optimization. |
| [xor-commutes](xor-commutes/) | RV32I | equivalent | equivalent | XOR with swapped operands. |
| [zero](zero/) | RV32I | equivalent | equivalent | Test whether a word is zero. |
