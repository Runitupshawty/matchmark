# builds-rules

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `dd0c12e44331` `Matchmark/Cli.lean`

Read each changed line of the file, and the code in Matchmark/Builds.lean that it calls. The command
line passes the path of the rules on and nothing else; how an answer becomes a word and an exit code
is as before. Rules only change mayDiffer, assume and memory of the claim file, which compare then
reads like any other. Tried 33 rules files on the two programs of the tests: none, one and both of
the objects, own fields that replace, empty and inherit those of all, memory with an alignment
condition, conditions that no input meets, and 20 files with a mistake. The saved claims had the
fields that the rules give, claims without a rule kept theirs, impossible conditions gave unknown,
and each mistake gave error with exit code 3 and its place, before a folder was made.
