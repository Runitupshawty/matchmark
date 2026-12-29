# moved-variables

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `ba22260837b7` `Matchmark/Trusted/Variables.lean`

Read Variables.lean in full, next to Calls.lean, twice: the first reading led to separate lists of
address registers for arguments and results, to equal numbers outside of all variables counting as
the same address, and to words that cannot be marked as addresses no longer counting for different.
Went through wrapping addresses, variables without bytes, parts that overlap a variable, bytes of
code, gp, the choice of a description for a named function, and which conditions of a start a caller
can meet. Proved in a file of my own: a function that returns its address argument is equivalent if
the result is an address, and different, so not equivalent, if the result is a number; an equal
number that lies in a variable is not the same address, and one outside is; the address just behind
the end is near, and the one after it is not. The proofs use only the three standard axioms.
