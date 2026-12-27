# keep-answers

Read on 2026-12-26 by an AI agent (claude-opus-5-6):

- `a2de360b6d85` `Matchmark/Cli.lean`

The whole change: every verdict of a comparison now comes from one place, which hands a found or a
kept proof to the judge together with the claim of this call, and an error with a kept proof leads
to a search. Tried with the built program and cache folders of its own, 48 runs with two claims that
are equivalent and two that are different: entries swapped between the claims, only the proof
swapped, the verdict turned around, the input changed or missing, the proof cut, empty or with one
digit changed. The verdict was right every time, and a kept proof was used only where it proves the
claim that was asked. Read the code of the cache folder as well, although no verdict rests on it.
Nothing was changed in Cli.lean.
