# Reporting a wrong verdict

The most serious mistake Matchmark can make is a wrong `equivalent`: somebody may put the new code into a machine
because of it. These are treated as security problems:

- `equivalent` for code that behaves differently, or `different` for code that does not,
- a certificate that `recheck` accepts although its claim is false,
- a certificate or claim file that makes Matchmark run something from it.

Please do not open a public issue for them. Use **[Report a vulnerability][report]** on GitHub, with the claim file or
the certificate, the output of `matchmark --version`, and why the answer is wrong.

[report]: https://github.com/Runitupshawty/matchmark/security/advisories/new

`unknown` is not a security problem. Please [open an issue][unknown] for it.

Fixes go into `main` and into the next release. Older releases get none.

[unknown]: https://github.com/Runitupshawty/matchmark/issues/new/choose
