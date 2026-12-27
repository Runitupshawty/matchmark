# markdown-report

Read on 2026-12-27 by an AI agent (claude-sonnet-5-6):

- `d3268936eff5` `Matchmark/Cli.lean`
- `51bbf23ac3f2` `Matchmark/Show.lean`

Ran 99 compare and recheck cases as text, JSON and Markdown (timing-affected ones again with more
time) and text and JSON also against main, which gave the same apart from how many trial runs fit.
Put 700 made-up texts through Show.fenced and whole answers through GitHub's Markdown reader, tried
the options, and planted 15 mistakes, of which only showing just the first differing place went
unnoticed; a test for it is added.
