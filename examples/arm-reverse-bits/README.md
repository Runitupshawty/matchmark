# arm-reverse-bits

`reverse32` from the boot ROM of the Raspberry Pi RP2040 reverses the order of the 32 bits of r0. It swaps
neighbouring bits, then pairs of bits, then groups of four, and reverses the bytes with `rev`. It loads its two
masks, 0xcccccccc and 0xf0f0f0f0, with `ldr r2, [pc, #imm]` from the words that the assembler puts behind
`bx lr`. The right side, written for this example and licensed under Apache-2.0, does the same in another way:
it swaps single bits, pairs and groups of four with the masks 0x55555555, 0x33333333 and 0x0f0f0f0f, and then
uses `rev`.

`left.s` is the function from `bootrom/bit_functions.S` of
[pico-bootrom-rp2040](https://github.com/raspberrypi/pico-bootrom-rp2040/blob/ef22cd8ede5bc007f81d7f2416b48db90f313434/bootrom/bit_functions.S#L71-L98)
at commit ef22cd8ede5bc007f81d7f2416b48db90f313434, under the BSD-3-Clause licence whose notice, conditions
and disclaimer stand at the top of the file. It is written in the older divided assembler syntax, in which
`lsr` and `and` set the flags. The copy leaves out the preprocessor lines and adds `.ltorg` behind `bx lr`, so
that the constants follow the function.

The source is Armv6-M assembly built with GNU as for Cortex-M0. Both functions start at a multiple of four, as
`.align 2` puts them, and the claim says so with `"align": 4`; without it the loads are not covered. The claim
compares all registers except r1, r2 and r3, and does not compare flags. It assumes an odd `lr`. See
`expected.json` for independent evidence.
