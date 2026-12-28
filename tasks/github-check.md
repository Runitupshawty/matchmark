---
title: Add a GitHub Action that checks a project's claim files
milestone: 5
order: 50
status: open
needs: first-release, keep-answers, markdown-report
size: medium
touches: action.yml, .github/workflows/check.yml, docs/github-check.md, README.md
check: tools/check.sh
---

## Goal

A project should be able to check its claims on each pull request with a few lines. Add an
[action](https://docs.github.com/en/actions/sharing-automations/creating-actions/creating-a-composite-action)
that installs Matchmark and compares a list of claim files.

## Done when

- A project adds one step with the paths of its claim files. The step fails if an answer is not the one that
  the project expects, and the summary shows every answer.
- `unknown` fails unless the project allows it for this claim by name.
- The action keeps the folder with [kept proofs](../docs/how-it-works.md#kept-proofs) from run to run, so a claim
  that did not change and has a kept proof is checked again but not searched for again.
- This repository uses the action on two of its own examples.
- `docs/github-check.md` has a complete example that somebody can copy.

## Notes

The action must not run anything from the project that uses it except the claim files.

[`actions/cache`](https://github.com/actions/cache) keeps a folder between runs. The judge checks every kept
proof, so a damaged folder cannot give a wrong verdict.
