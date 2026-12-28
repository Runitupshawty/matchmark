# arm-register-shifts

Read on 2026-12-28 by an AI agent (claude-sonnet-5-6):

- `242c3600b15d` `Matchmark/Show.lean`
- `2ec2fe8c8d64` `Matchmark/Trusted/Armv6M.lean`

Compared decode with a decoder written from the manual's encodings for all 65,536 halfwords (192
new, none of the earlier 17,186 changed), exec with a Python model of the pseudocode on 111,872 runs
and 800 new QEMU runs, and reassembled the printed text of all 256 new halfwords, with no
difference. Of 73 claims about pairs of short programs and 12 one-bit changes of them, one stayed
unknown and none of the other answers contradicted the Python model on random or named inputs. Four
further planted mistakes, three in the model and one in Show.lean, were each noticed by the tests.
