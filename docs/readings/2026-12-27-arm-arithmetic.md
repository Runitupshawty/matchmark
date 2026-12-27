# arm-arithmetic

Read on 2026-12-27 by an AI agent (claude-sonnet-5-6):

- `e86228155ff8` `Matchmark/Show.lean`
- `47f547bf0112` `Matchmark/Trusted/Armv6M.lean`

Compared all 65,536 halfwords with origin/main, objdump and DDI 0419E: only the 256 new encodings
differ, and Show writes them as objdump does while the 3,201 earlier words read as before. 32,768
runs of the new instructions and 36,000 of the old ones matched a simulator written from the manual
(5,596 of them also on QEMU), and 160 made-up claims gave 60 equivalent and 100 different answers,
none contradicted by it. All 10 planted mistakes failed a test; Arm certificates from origin/main
are now rejected and a RISC-V one is still accepted.
