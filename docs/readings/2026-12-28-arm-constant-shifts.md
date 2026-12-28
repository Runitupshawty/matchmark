# arm-constant-shifts

Read on 2026-12-28 by an AI agent (claude-sonnet-5-6):

- `3d935a26ce91` `Matchmark/Show.lean`
- `9b03b90df90e` `Matchmark/Trusted/Armv6M.lean`

Compared all 65,536 halfwords with a separate Python decoder (14,785 covered, 6,144 of them new, the
8,641 from before unchanged), 53,392 runs of the model with a machine written from the manual's
pseudocode and 1,600 new cases with QEMU, assembled the printed text of all 6,144 new halfwords back
to the same words, and compared 81 claims on Arm with the machine: no difference was found. `lsrs`
by a register is equal by `rfl` to the definition on main, and the tests noticed four planted
mistakes of the reader's own.
