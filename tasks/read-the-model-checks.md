---
title: Read the scripts that compare the models with other tools
milestone: 6
order: 25
status: open
needs:
size: medium
touches: docs/readings, tasks
check: tools/check.sh readings links tasks
---

## Goal

Trust in the processor models rests on [comparisons with other tools](../docs/model-check.md). If one of the scripts
behind them drops cases or skips a comparison, everything still looks fine. Files that verdicts rest on are read by
somebody who did not write them. These scripts should have such a reading too.

## Done when

- Somebody who did not write them has read `tools/model_check.py`, `tools/arm_model_check.py`,
  `tools/arm_decode_check.py`, `Tests/ModelCheck.lean`, `Tests/ArmModelCheck.lean` and `Tests/ArmDecode.lean`.
- A page in [`docs/readings`](../docs/readings/README.md) has the date, who read, and each file with the first twelve
  digits of its Git name, in the form of the other pages.
- The page says for each file which ways to pass without a real comparison were tried, among them: a case that is
  dropped, a comparison that is left out, a wrong expected value, an empty or short record, and a tool that fails.
- Each mistake that was found is a new task, or is repaired in a pull request of its own.

## Notes

`tools/readings.py add` only takes files that verdicts rest on, so this page is written by hand. `git hash-object FILE`
gives the name of a file.

[Planted mistakes](../docs/model-check.md#planted-mistakes) are in the models. For this reading, plant them in the scripts
and in the records in `Tests/data/`, in a copy of the repository, and see whether `lake test` or the script notices.
