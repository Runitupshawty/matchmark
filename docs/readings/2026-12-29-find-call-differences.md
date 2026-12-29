# find-call-differences

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `05ae49464d02` `Matchmark/Cli.lean`

Read each changed line of Matchmark/Cli.lean, once more after main was merged. A claim with calls
now goes to the kept proofs and to the search like any other claim. The proposal callsDifferent
becomes the verdict different without an input, and the judge has to accept its proof as before. No
line changes how a verdict or an exit code comes about otherwise. The lines of the search stand
before the answer, in the field example and in a block of code; each goes through Show.printable,
and the block is fenced longer than any fence in it. Only an answer different can have them. Tried
24 claims of my own as text: a call left out, another argument, another order, a register that the
description says may be read, one that nobody reads, a saved register that is lost, a misaligned
stack, buffers in the frame and of the caller, conditions, and a function that does not return. Each
different was a real difference, each look-alike got unknown with a true reason. Names of functions
with a line break, a carriage return, an escape character, U+202E and a fence of code made no line
of their own in text and Markdown.
