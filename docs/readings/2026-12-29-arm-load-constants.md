# arm-load-constants

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `37921a5fe668` `Matchmark/Cli.lean`
- `85c885dc25ba` `Matchmark/Show.lean`
- `4cb76c527f6c` `Matchmark/Trusted/ArmClaim.lean`
- `e29200c9ddac` `Matchmark/Trusted/Armv6M.lean`
- `b3b6034050f1` `Matchmark/Trusted/Challenge.lean`
- `ab531ff40cf4` `Matchmark/Trusted/ClaimFile.lean`

Read the whole change of the trusted files: the load in Armv6M.lean, the field align in
ArmClaim.lean, its key in ClaimFile.lean, and what Challenge.lean, Show.lean and Cli.lean do with
both. Compared all 2,048 words of ldr with pc with a fresh objdump listing: register, offset and
target address agree with the model. Ran fourteen claims of my own through matchmark: the same
constant at another position, a wrong offset, swapped halves, no align, a word half outside of the
code, an offset behind the code, flags compared and not compared, and loads of the code's own
instructions. Each answer was the right one, or unknown with the reason. The values 2, "4" and true
of align, and align in a RISC-V claim, were refused. Ran the Arm test groups, text for people, claim
files and command, and two planted mistakes, both noticed.
