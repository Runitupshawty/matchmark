---
name: split-work-into-tasks
description: Use when work is too large for one sitting or when writing or changing a task file.
---

# Split work into tasks

Read [the task README](../../../README.md) for the fields and queue commands.

## 1. Decide whether work needs a task

- Write a task when another worker can take it up without asking anyone.
- Put a small repair in the pull request at hand.
- Do not make a task for work that serves no line of the roadmap.

## 2. Cut a visible slice

- Give each task one visible result, one check command and one pull request a stranger can read in one go.
- Treat more than about six **Done when** lines, “and then” in the goal, or model, proof and command-line
  changes together as signs to split.
- Split a useful independent part from the rest.
- Give a large unresolved decision its own task and design page; make a small decision in the task.
- Start with the smallest meaningful slice from the command line to the answer.
- Add a task for each visible expansion, rather than separating work by file or layer.
- Keep main whole: unsupported cases give a clear message or `unknown`, never a wrong answer.
- Give preparatory work a task only when a test shows it works.

## 3. Order the work

- Put in `needs` only a task that must merge before this work can start; ask what fails without it.
- Order or relate ready tasks that change the same lines.
- Put surveys, measurements and real-program trials as early as their needs allow.
- See [prove-memory](../../../prove-memory.md),
  [conditions-about-addresses](../../../conditions-about-addresses.md),
  [sums-with-one-base](../../../sums-with-one-base.md), [separate-buffers](../../../separate-buffers.md),
  [bytes-in-memory](../../../bytes-in-memory.md) and
  [calculated-addresses](../../../calculated-addresses.md) for related slices.

## 4. Write the task

- State who has the problem and what they can do after the work.
- Make each **Done when** line observable: a command and output, a file and its contents, a test that fails
  without the change, or a target number.
- Say which wrong inputs are refused and what message they get.
- Say what stays the same, such as existing example answers.
- Name the page and what it says instead of writing a generic documentation or tests line.
- Put in **Notes** the functions, files, measured numbers, manual sections, workable approaches and traps a
  worker needs.
- State what is settled as a fact, in one sentence. Give a reason only where a worker needs it.
- Use short sentences in the present tense. A task becomes a public issue: write it for a stranger.

## 5. Check the queue

```sh
python3 tools/tasks.py check
python3 tools/links.py
python3 tools/tasks.py list --here
```

- Check the order and that at least one new task is ready when its external prerequisites are done.
- If none is ready, verify each blocking prerequisite is necessary and can be taken from the queue.
- Read each task alone as someone who knows only the README: can they start and tell when they are done?

## If a task has an earlier attempt

- Run `python3 tools/tasks.py show ID` and read the last attempt.
- Cut the task where the attempt stops and put its findings in Notes.

## If two tasks need each other

Make them one task, or put their shared part in a third task that comes first.

## If all new tasks have the same Done when

The cut may follow files instead of visible results. Cut again along what works.

## If an existing task becomes several

Keep its ID on the part that best fits its title; other pages can link to it.
Run `git grep ID -- tasks docs` to find those references.
