# Two HT3 windows on the legacy signer

The legacy launch uses `Signer.image`. The submission-level signer
can use a different image with the same HT3 instructions. The region
comparison in `SignLogHT3Clear2752` gives zero differences over the
645 shared instructions. The tip window at 0x5b40 contains 77 words
and ends at the twin window at 0x5c74. The latter contains 17 words.

For both windows use the same concrete slice of the shared tree code
and check the legacy prefix directly with `CodeAt.of_take`.
The launch and matched-pair proofs can then refer to the legacy
lemmas without changing the submission-level statements.
