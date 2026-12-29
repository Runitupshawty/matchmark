# Certificates

`matchmark compare CLAIM --certificate FOLDER` keeps a verdict together with its proof. Whoever gets
the folder can check it without trusting you, your computer or the search that found the proof:

```sh
matchmark recheck FOLDER --claim CLAIM
```

Always give your own claim file with `--claim`. Without it you only learn that the proof is good for
the question in the folder, and you have to compare that question with yours by eye.

## What is in the folder

| File | What it is |
|---|---|
| `claim.json` | The [claim](claim-file.md), with all code written out |
| `certificate.json` | The verdict and what goes with it |
| `proof.export` | The proof, in the format read by the proof checkers of Lean, the language Matchmark is written in. About 8 to 11 MB for `different`, and 23 MB or more for `equivalent` |

`certificate.json` has these keys:

| Key | Meaning |
|---|---|
| `format` | Always `1` |
| `verdict` | `equivalent` or `different` |
| `input` | Only with `different`: [values](#the-input) that show a difference. All other registers and bytes of memory are 0 |
| `madeBy` | The version of Matchmark, and the version of Lean it was built with |
| `proofCheckers` | The programs that accepted the proof when the certificate was written |
| `axioms` | What the proof may take for granted in mathematics: Lean's three standard axioms |
| `takesForGranted` | What has to be true about the real world for the verdict to hold there |
| `doesNotSay` | What the verdict leaves open |

`recheck` believes none of this. It reads the claim, the verdict and the proof, writes the exact
statement down itself and has the proof judged again.

For a claim with memory, `claim.json` includes its parts and conditions, and `takesForGranted`
records that memory is plain memory without devices, other threads, interrupts or self-modifying code.

A [claim with calls](claim-file.md#claims-with-calls) has no `input`, also with `different`: the proof shows the
difference. Its `takesForGranted` adds that nothing but the named functions changes the state of a side, that whoever
calls the function relies only on what its description names, and one line for each named function: that it meets
its description under `calls` in `claim.json`. [What the answer takes for
granted](design/calls.md#what-the-answer-takes-for-granted) says more.

Arm certificates name the Arm processor model and assume entry in Thumb state, the only instruction set
state that Arm Cortex-M processors have. Exception return is not modeled; see [State and
results](design/cortex-m.md#state-and-results).

## The input

`input` has the first value of each register that is not 0. Arm inputs also have `N`, `Z`, `C` and `V`, which are
true or false. If bytes of memory count, they are in `memory`: each row starts at an address and has up to 16
bytes, one after another, as numbers in base 16. A part of memory with nothing but zeros has no row.

```json
"input": {"a0": "0x00001000", "memory": {"0x00001024": "01 00 00 00"}}
```

`recheck` runs both sides with it and prints what differs. If nothing does, it rejects the certificate.

## Check by hand with Lean

This example checks an `equivalent` certificate for [add-commutes](../examples/add-commutes/claim.json)
without running Matchmark. It needs macOS or Linux, Bash, Git, Python 3 and
[Lean installed with elan](https://github.com/leanprover/elan). elan installs the pinned Lean version if
necessary.

A certificate is checked with the source of the version that made it, because a changed processor model
changes the statement. Read the two trusted files before using them. The example's claim has no input
conditions, and registers 5, 6, 7 and 28–31 (t0–t6) may differ. The instruction words and the `Equivalent`
verdict in `Challenge.lean` are written out below: compare them with your own claim and the verdict you
expect, not only with the certificate. For another claim, write its own statement; use `claim.Different` for
the verdict `different`. The `sorry` leaves the statement open; the exported proof must still prove it and pass
the axiom check.

In an empty folder, set `CERTIFICATE` to the absolute path of the certificate and `VERSION` to the version of
Matchmark in its `madeBy`, such as `0.1.0`. A program built from the source can have the version number of a
release and different code. For its certificate, ask the maker which commit was built, take
`--branch "v$VERSION"` out of the script, and add `git -C source checkout -q COMMIT` after the `git clone`
line. Then run:

```bash
set -eu
mkdir check-certificate
cd check-certificate
git clone -q --branch "v$VERSION" https://github.com/Runitupshawty/matchmark.git source
mkdir -p judge/Matchmark/Trusted
cp source/lean-toolchain judge/
cp source/Matchmark/Trusted/{RV32,Claim}.lean judge/Matchmark/Trusted/
cp "$CERTIFICATE/proof.export" judge/
cd judge
cat > lakefile.toml <<'TOML'
name = "judged"
[[lean_lib]]
name = "Matchmark"
globs = ["Matchmark.+"]
[[lean_lib]]
name = "Challenge"
[[lean_lib]]
name = "Solution"
TOML
cat > Challenge.lean <<'LEAN'
import Matchmark.Trusted.Claim
open Matchmark Matchmark.RV32
def claim : Claim where
  left := [0x00b50533#32, 0x00008067#32]
  right := [0x00a58533#32, 0x00008067#32]
  assume := []
  mayDiffer := [5#5, 6#5, 7#5, 28#5, 29#5, 30#5, 31#5]
theorem verdict : claim.Equivalent := by
  sorry
LEAN
cat > comparator.json <<'JSON'
{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["verdict"],"definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"]}
JSON
lake build Matchmark
lake comparator --config comparator.json --solution-from-export proof.export --paranoid --inadvisably-no-sandbox --json > report.json
python3 - <<'PY'
import json
r = json.load(open('report.json'))
assert r['judgement'] == 'accepted'
steps = r['report']
for name in ('resolve_dependencies', 'build_challenge', 'export_challenge', 'compare_statements', 'check_axioms'):
    assert steps[name]['judgement'] == 'success', name
checkers = steps['kernel_reports']
assert 'Lean default' in checkers and checkers
assert all(v['judgement'] == 'success' for v in checkers.values())
print('accepted; all steps succeeded; checkers:', ', '.join(sorted(checkers)))
PY
```

`report.json` contains the full comparator report. The last line should say `accepted`, followed by
successful checker names. A nonzero command, a failed assertion, a missing checker, or a different
report is not an accepted verdict. The Python check requires success from every reported checker and
Lean's default kernel, as well as the statement comparison and axiom check. The comparator checks
that the definitions used by the proof match the ones in the independently written statement. The
sandbox, which confines the building of Lean source, is off because the solution is imported as data
and not built.

This still trusts the selected trusted model and claim definitions, Lean and its checkers, the
operating system and hardware, and your reading of the statement and machine code. It does not
establish that the model covers every real processor behavior. See [what you have to trust](trusted-base.md).

## What makes a certificate worthless

`recheck` answers `rejected` if the proof does not prove this verdict for this claim, if it uses any
other axiom, if a proof checker refuses it, or if a file is missing or not as Matchmark writes it. It
never builds or runs anything from the folder.

A certificate is checked with the versions of Matchmark and Lean that made it, because the proof is
about that version's processor model. After a change to the model the proof has to be made again, and
`recheck` rejects the old one. The reason names the program that made the certificate and the one that
checks it only if their version of Matchmark or of Lean differs.
