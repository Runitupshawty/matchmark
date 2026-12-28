# try-inputs-with-memory

Read on 2026-12-28 by an AI agent (claude-sonnet-5-6):

- `18f1b82ae265` `Matchmark/Certificate.lean`
- `e61dbf8106bf` `Matchmark/Cli.lean`
- `b990855afb1d` `Matchmark/Show.lean`

Checked 53 different answers on memory claims against a separate RV32I machine, all matching, and
one unknown where both sides are equal. Read back 4000 made-up inputs unchanged, tried about 66
changed certificates on 6 claims, and compared the output for 15 claims without memory with main,
which is identical. Of 6 planted mistakes in the trusted files, the tests missed one, for a
certificate row longer than 4 bytes, and a test for it is added.
