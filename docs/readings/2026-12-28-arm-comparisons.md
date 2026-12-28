# arm-comparisons

Read on 2026-12-28 by an AI agent (claude-sonnet-5-6):

- `cc1ca4653a0e` `Matchmark/Show.lean`
- `9e9c6f3a63a4` `Matchmark/Trusted/Armv6M.lean`

I compared the model with a decoder and a flag machine written from knowledge of the manual and the bit table of the design page, with GNU as as a second source: all 65,536 halfwords
agree, 17,186 are covered (14,785 before, none changed), 115,600 runs and 2,400 new QEMU runs agree,
and GNU as turns the printed text of all 2,401 new halfwords back into the same halfword. 88 claims
got no answer that the machine contradicts (3 were unknown, each with a halfword outside the model),
and 7 old answers and the text of 16 old Arm examples are unchanged. Four planted mistakes were all
noticed; certificates made before this change are rejected because the model differs, and a
`different` answer can name an `sp` that no processor holds, which the Arm design page says.
