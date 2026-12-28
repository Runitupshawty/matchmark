# compare-builds

Read on 2026-12-28 by an AI agent (claude-sonnet-5-6):

- `0b9ee4b4543c` `Matchmark/Cli.lean`

Ran 37 command lines through this version and main, which differ only in the four new help lines,
and 20 wrong uses of builds, all of which exit 3. An independent list from nm and objdump agreed on
36 pairs with 272 function names; code without a symbol, a short symbol size and another entry
address gave exit code 0 and crafted names forged lines, which Builds.lean now prevents. Planted
mistakes: 2 in Cli.lean and 4 in Builds.lean, all noticed after adding tests.
