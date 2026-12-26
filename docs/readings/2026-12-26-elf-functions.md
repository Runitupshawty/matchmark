# elf-functions

Read on 2026-12-26 by an AI agent (claude-opus-5-6):

- `5c79b89ce758` `Matchmark/Cli.lean`

Only the new command, its help and the sentence about exit codes differ from the version on `main`.
28 calls of the other commands, right and wrong ones, gave the same output and exit code as the
program from `main`. 25 wrong calls of `claim` all gave `error`, exit code 3 and no part of a claim:
too few or too many files, options that are missing, unknown or given twice, `--json`, files that
are missing, empty, closed to the reader or not ELF, and functions that are missing, there twice,
without a size or not linked yet. A file cut at every length, and 864 files with up to three changed
bytes, gave either such an error or a whole claim. Functions compiled in five ways gave 29 claims,
each with the code that `objdump` prints. A claim made by the command went through `show` and came
out `equivalent` from `compare`, accepted by all checkers. An error is printed where the claim would
be, so after `> claim.json` it stands in that file and not on the screen. `compare` refuses such a
file, so this cannot give a wrong verdict.
