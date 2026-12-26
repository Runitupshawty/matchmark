# arm-claim-file

Read on 2026-12-26 by an AI agent (claude-opus-5-6):

- `df7cdf9647e2` `Matchmark/Certificate.lean`
- `5634e60e1889` `Matchmark/Cli.lean`
- `c569bdb61187` `Matchmark/Show.lean`
- `b6878b5058a6` `Matchmark/Trusted/ClaimFile.lean`

RISC-V stays as it was. All 38 claims in `examples/` print the same text as with the program from
`main`. A RISC-V certificate has the same bytes in all three files, and each program accepts the
certificate of the other. For Arm, the model has no fall-through into a return, so the number of
halfwords is enough as a limit when an input is run. 19 claim files with unusual or wrong parts gave
the right words or an error that names the place: ranges up to `r14` and `r15`, `r00`, `pc` in a
condition, bits and values written as text, as a fraction or as `true`, an empty condition, unknown
keys. Certificates were tried with an even `lr`, two names for `lr`, a missing flag, no input, the
claim of another certificate and a claim for the other processor; all are refused. The five planted
mistakes are noticed. The whole text of an Arm claim, and which registers and flags an input shows,
had no test and have one now. One thing got worse without touching a verdict: a claim that comes
through a pipe, such as `matchmark show <(...)`, ends in an error, because the file is now read
twice. A pull request of its own repairs that.
