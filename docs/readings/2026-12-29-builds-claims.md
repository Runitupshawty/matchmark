# builds-claims

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `32e0c7daf1fd` `Matchmark/Cli.lean`

They read each changed line of the command line and all of `Builds.lean`, which it calls. `compare`
and `recheck` keep their steps: only the reading of `--seconds` has moved to a function of its own.
`builds --claims` takes the word of each answer from `compare`, and nothing else can print
`equivalent` or `different`. They tried the command on programs from GCC with an equal, a different
and an unknown function, with a change in a table only, with two names that differ in upper and
lower case, without the judge, with wrong options, and with a folder that is a file, has files or
cannot be written. Each exit code was the one that the help names.
