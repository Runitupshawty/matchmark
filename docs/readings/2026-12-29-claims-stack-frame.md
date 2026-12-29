# claims-stack-frame

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `4414b4024c66` `Matchmark/Cli.lean`

Read each changed line of Matchmark/Cli.lean. An answer for a claim that names memory has two more
keys in JSON, the parts of memory and the conditions, and an answer without a verdict ends with what
the claim covers. Both come from the claim that was compared, through the functions that
Matchmark/Show.lean has for them, and hold only registers, numbers and words of Matchmark's own, no
name from a file. No line changes how a verdict comes about. Compiled 15 functions with GCC for
speed and for size, with frames of 16 to 2400 bytes, frames of different sizes, an early return
before the frame, an argument on the caller's stack, a frame pointer, an array of variable length
and a call. The frame in each claim had the size in the listing, and the array of variable length
got no frame. Functions that do the same got equivalent or unknown, a planted difference and a
function that returns a value of its frame that it never stored got different, and rules that take
the frame or the condition on sp away did so.
