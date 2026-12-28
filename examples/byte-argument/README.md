# byte-argument

Whether a byte is above 9. The left function takes an `unsigned char`, so its code relies on the caller, which extends
such an argument to 32 bits with zeros. The right one takes 32 bits and clears the upper 24 itself. Both were written
for this example.

The claim says that `a0` is below 256, as it is in every call of the left function. Without this condition the answer is
`different`: for 256 the left function returns 1 and the right one 0.
[Claim files](../../docs/claim-file.md#from-compiled-functions) says when a claim needs such a condition.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32 -O2`. The claim compares all registers except `t0` through `t6`. See
`expected.json` for the independent evidence.
