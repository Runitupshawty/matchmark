# arm-constant-sums

Read on 2026-12-27 by an AI agent (claude-sonnet-5-6):

- `7ea1b53ea5e9` `Matchmark/Show.lean`
- `4c624d667109` `Matchmark/Trusted/Armv6M.lean`

Compared all 65,536 halfwords with a separate Python decoder (5,184 new, 8,641 covered, the 3,457
old ones unchanged), 67,392 runs of the new sums with a model of AddWithCarry and 1,500 with QEMU,
and the printed text of all covered halfwords through the assembler; no differences. 180 claims gave
no answer against that machine, 68 old outputs were byte for byte as on main, certificates from main
were refused, and four planted mistakes were all noticed.
