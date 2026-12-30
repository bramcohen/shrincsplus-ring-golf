# From conditioned rows to the signing failure term

## Approach

The root mark depends on the oracle. Apply the weighted estimate separately
on each mark, restricting the good-key event to that mark. Use the same
oracle in the missing-root test, the root computation and the sign run.

## Estimate

The new test adds only queries already covered by the layer-three
predicate of [SignLogKeyScan2752](SignLogKeyScan2752.md). The sum of the
eligible masses over marks is at most one. The bound remains 2^−395.

## Proof

Use the partition in `Uniform2752GiveUpMarks` with the full, unnarrowed
root pair and the token map of `SignTopTokens`. The mark assigned to an
absent root is arbitrary since the missing-root test already excludes it.
On an eligible hash, evaluating the two maps in the keygen plan proves
that a pair exists. Its mark equals the conditioned value, so the machine
need only prove exhaustion for its actual pair. For each mark the domain
can depend on the key, message and mark. Apply the static root query lemma
to both parts of the test and use the physical rate and stage facts in the
weighted theorem. Sum before dropping the eligibility weight. The joint
law in the completeness statement is definitionally the same computation.
