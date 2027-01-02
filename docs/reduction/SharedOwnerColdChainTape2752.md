# Exact block tape of one cold Owner cache fill

The unit counted here is the chain fill at a single cold quarter or
half cell after its operands are available. It takes eight
compression blocks on the physical installed trace that supplies
the cache-cell payload.

In `SignLogA5ChainSplit2752`, the `replay` argument already
extracts one native ECALL with `single` and identifies its
preparation with `sameCall`. The two surrounding instruction runs
are ordinary. Retain their empty traces and the singleton HASH
trace. `Prepared.input` identifies the observed query with
`Signer.MenuChain.query`, a `mkQuery 1`, so the block sum is one.
Both the query's permission and its one-block charge come from
that exact input equality.

In `SignLogA5MenuChain2752`, `first` has this one-block tape
from the initial pair. For an intermediate state at degree countdown
`n`, the tape of `tail` has charge `n`. At zero, the degree test
and exit are ordinary. At successor, the degree test is ordinary,
`unaryStep` contributes exactly one, and the inductive tail
contributes `n`. The position of the retained mark affects ordinary
instruction lengths only. The chain begins at countdown seven, so
`run` reaches the same `Done` with charge one plus seven.

This receipt can refine the quarter miss proof. Its 15-instruction
arm is ordinary. The miss reaches the exact filled endpoint after
258 instructions and carries eight blocks. The separate warm test
has an empty tape and leaves the hot set unchanged. After proving
both local branches, pair the eight blocks with
`Cache.blockCredit_consume` at the new cell. Nested half work and
the final tip HASH are counted separately.
