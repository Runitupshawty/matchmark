# Check claims on every pull request

A project can keep [claim files](claim-file.md) next to its code and let GitHub compare them on every change. The
action in this repository installs Matchmark, compares each file and shows the answers in the summary of the run. The
step fails if an answer is not the one that you expect.

## A complete example

Save this as `.github/workflows/matchmark.yml`. The two files in `claims/` stand for your own.

```yaml
name: Matchmark

on:
  push:
    branches: [main]
  pull_request:

permissions:
  contents: read

jobs:
  claims:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: actions/checkout@v7
      - uses: Runitupshawty/matchmark@main
        with:
          claims: |
            claims/parse.json
            claims/checksum.json: equivalent or unknown
```

`@main` takes the action as it is at the time of the run. To decide yourself when it changes, write the full hash of a
commit there, or the tag of a release above 0.1.0.

A claim file holds the machine code of both versions. The action compares what is in the file and does not build your
project. If the claims should follow your code, let a step before it build the program and write them with
[`matchmark claim`](claim-file.md#from-compiled-functions). Such a step runs code of the pull request, the action does
not: it reads the claim files and nothing else from the project.

## The list of claims

Each line has the path of one file, from the top folder of the project. After a colon come the answers that you accept:

| Line | The step fails unless the answer is |
|---|---|
| `claims/parse.json` | `equivalent` |
| `claims/old-bug.json: different` | `different` |
| `claims/checksum.json: equivalent or unknown` | `equivalent` or `unknown` |

So `unknown` always fails, except for a claim whose line allows it. An error, such as a file that is missing or has a
mistake, fails in any case. All claims are compared, also after one has failed. If the list itself has a mistake,
nothing is compared.

## Settings

| Name | Meaning |
|---|---|
| `claims` | The list above. It has to be there. |
| `seconds` | How long to search for a proof of each claim, 60 if not given |
| `version` | Which [release](https://github.com/Runitupshawty/matchmark/releases) to install, such as `0.1.0`. If not given, it is the one that belongs to the action. |

The action runs on Linux (x86-64 or Arm) and on macOS (Apple silicon), and needs Python 3, which the computers of GitHub
have. Each run downloads Lean, about 3 GB when it is unpacked.

## Kept proofs

The action keeps the [proofs that were found](how-it-works.md#kept-proofs) in the
[cache](https://docs.github.com/en/actions/concepts/workflows-and-actions/dependency-caching) of your repository. A
claim that did not change is not searched for again: the judge checks the kept proof, which takes a few seconds. A
damaged or forged cache cannot give a wrong answer, because the judge checks every proof together with the claim.

An answer can change without a change to the claim. `unknown` is searched for again each time, and a slower computer can
run out of time. Give such a claim more `seconds`, or allow `unknown` for it.

A kept proof includes the machine code of its claim. GitHub's cache can be read by every workflow of the repository,
also by those of pull requests from outside.
