---
title: Cover Armv6-M loads of constants that stand behind the code
milestone: 4
order: 180
status: done
needs: arm-constant-shifts, arm-bytes
size: medium
touches: Matchmark/Trusted, Matchmark/Show.lean, Matchmark/Cli.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

A number like `0xf0f0f0f0` does not fit into a 16-bit instruction. Compilers put such numbers behind the code of a
function and load them with `ldr Rt, [pc, #i]`. Code with this instruction gets `unknown`. Matchmark should cover it.

## Done when

- Matchmark covers `ldr Rt, [pc, #i]` in the model and in both searches if the word that it loads is in the listed code.
  If it is not, the instruction is not covered. No other load instruction is covered.
- With `"align": 4`, a claim for Armv6-M says that both pieces of code start at a multiple of four. Without it, code
  with this instruction gets `unknown`. The reason names the key and says to add it only if both functions really start
  at a multiple of four.
- `matchmark show` says that the code starts at a multiple of four, and shows a loaded word as a number.
- The records of objdump and QEMU have the instruction at a multiple of four and two bytes behind one.
  `tools/plant_mistakes.py` has mistakes for it that are all noticed, and one of them leaves out the rounding.
- An example compares `reverse32` from the boot ROM of the RP2040, a Cortex-M0+ chip, with code that swaps single bits,
  then pairs, then groups of four, and then reverses the four bytes with `rev`.
- [The table of instructions](../docs/design/cortex-m.md#first-instructions) has the instruction, and the text above it
  says that Matchmark covers only chips that store the lowest byte of a number first.
  [How the model is checked](../docs/model-check.md) has the new numbers.
- [The page about claim files](../docs/claim-file.md#armv6-m-claims) describes `align`. It says that this load is not
  covered in a function that does not start at a multiple of four.

## Notes

The bits are `01001tttiiiiiiii`. The word is at the address of the instruction plus 4, rounded down to a multiple of
four, plus four times the constant ([manual](https://developer.arm.com/documentation/ddi0419/latest), section A6.7).
Because of the rounding, the same code loads from another place if it starts two bytes behind a multiple of four.

The model needs no memory for this. The word consists of two halfwords of the listed code, the lower half first. This
holds only for a chip that stores the lowest byte of a number first.

[`reverse32`][reverse32] comes under the licence BSD-3-Clause. The example keeps the notice at the top of the file, and
the conditions and the disclaimer from [`LICENSE.TXT`][bootrom-licence]. The file uses an older form of assembler, in
which `lsr`, `and` and `eor` stand for the instructions that set flags. The function's constants stand behind the last
function of the file, so a copy of the function needs a `.ltorg` behind its `bx lr`.

`popcount32` in the same file has three such constants and a multiplication. It is a good example for
[arm-multiply](arm-multiply.md).

[reverse32]: https://github.com/raspberrypi/pico-bootrom-rp2040/blob/ef22cd8ede5bc007f81d7f2416b48db90f313434/bootrom/bit_functions.S#L71-L98
[bootrom-licence]: https://github.com/raspberrypi/pico-bootrom-rp2040/blob/ef22cd8ede5bc007f81d7f2416b48db90f313434/LICENSE.TXT
