# say-what-was-not-tried

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `5b4140b81a46` `Matchmark/Cli.lean`
- `78c61aae2a19` `Matchmark/Show.lean`

Read each changed line of Matchmark/Cli.lean and Matchmark/Show.lean, once more after main was
merged. Below `equivalent` an answer can have up to three more lines: the instructions of each side
that no trial run got to, and that neither side writes anything that is compared. They are made of
numbers and fixed words, no name from a file, and come after the verdict and its checkers. No line
changes how a verdict or an exit code comes about, and an answer `different` or `unknown` gets none
of them. Compared all 108 examples: only count-quoted gets a line, for the way behind a backslash.
Tried seven claims of my own: a condition that shuts one side of a branch, a branch that is taken
only for one number, registers that may all differ, code of a single return, a store to the stack
that is not compared, and a pair that differs. Each line was right, no line was missing that the
document promises, and `recheck` gave only the line about what is written.
