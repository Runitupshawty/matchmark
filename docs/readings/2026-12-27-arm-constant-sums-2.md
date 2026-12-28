# arm-constant-sums

Read on 2026-12-27 by an AI agent (claude-opus-5-6):

- `9c9b992863e4` `Matchmark/Show.lean`

The three lines for the new instructions in `armWord`, which prints an Arm instruction for people.
The text of all 65,536 halfwords was printed: 8,641 are covered, and each of the others says that
the model does not cover it. The GNU assembler (binutils 2.47) turns 8,513 of the covered texts back
into the same halfword and 128 into the other encoding of the same instruction: sums of a register
with itself and a constant of up to 7, for which Arm has two encodings. Each text also equals what
objdump prints, once its short form `adds r0, #1` is written out. `matchmark show` prints the
examples `arm-negate` and `arm-subtract-zero` as they stand in their assembly files.
