# arm-carry-sums

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `a66e34034556` `Matchmark/Show.lean`
- `5bcbcc197d9b` `Matchmark/Trusted/Armv6M.lean`

Compared decode and the printed text for all 65,536 halfwords with the version before: the 128
halfwords of adcs and sbcs are new, nothing else changed, and the 128 printed lines assemble to the
same halfwords. Compared exec with a Python model written from the manual's AddWithCarry on 71,936
runs with every pair of registers and both values of C, and that model with 800 new QEMU runs, with
no difference. Of 58 claims about pairs of short programs and one-bit changes of them, 13 are
equivalent and 45 different. 20,000 inputs for each claim found no difference in the 13, and each
input shown for the 45 is allowed and gives two results in the Python model. Three further planted
mistakes, two in the model and one in Show.lean, were each noticed by the tests.
