# arm-different

Read on 2026-12-26 by an AI agent (claude-opus-5-6):

- `1b1d5428de86` `Matchmark/Cli.lean`

I followed how a proposal for an Arm claim is judged and shown. I asked the command about 64 made-up
Arm claims and compared its answers with a simulator of my own, written from the manual: all 34
differences were right, with the input, the registers and the flags shown for them, and each
certificate held for its claim. For the other 30 a plain search with the simulator found no
difference either. I changed the input, the claim, the verdict and the proof in certificates, used
proofs for the other processor, and handed in good proofs with a wrong input, a wrong kind of input
or a wrong verdict: none of them got a verdict.
