# builds-output-formats

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `8d0a4fec83ee` `Matchmark/Cli.lean`

Read the change to Matchmark/Cli.lean and the reports in Matchmark/Builds.lean that it prints. Ran
matchmark builds on two linked programs in all three formats, with and without --claims: function
names with four backquotes, quotes, HTML, a pipe, a line break and a tab, one pair each that is
equivalent, different and unknown, and data that differs. Categories, answers, claim files and exit
codes were the same in all formats, the names stayed inside their blocks of code, and the JSON could
be parsed. A missing file, a claim folder that is not empty, --json with --markdown, --seconds
without --claims and a single file all gave an error and exit code 3.
