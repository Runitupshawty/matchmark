# Arithmetic benchmark

1 of 5 pairs settled; 1 within 120 seconds.

| Pair | Verdict | Seconds | Reason |
|---|---|---:|---|
| min | unknown | 1.17 | the model does not cover instruction 1 of the left code, 00b57463 |
| max | unknown | 1.17 | the model does not cover instruction 1 of the left code, 00a5f463 |
| average | unknown | 11.42 | 1789321 inputs gave the same results, and a SAT solver found that no input can differ. That is not yet a proof that Lean's kernel can check. Left to prove: (a0 ^^^ a1) >>> 1 + (a0 &&& a1) = a0 >>> 1 + a1 >>> 1 + (a0 &&& a1 &&& 1) |
| parity | unknown | 73.42 | 6827000 inputs gave the same results, but there is no proof that all inputs do. A SAT solver named an input, but the results for it are the same. |
| clear | equivalent | 11.17 |  |
