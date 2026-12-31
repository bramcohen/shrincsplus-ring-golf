# Classification of the startup queries

## Approach

A launch can be admitted by the static stage guard if its queries come
from the actual top tree and the seed block. Classify the concrete calls
before forgetting the circuit kind. The layer and tag in `KeyWord` do
not specify the kind of a circuit.

## Estimate

The chain and fold calls use kind zero. The tip and join use kinds one
and two. All three have layer three. The exceptional encodings for
merging and repeating public keys also belong to the common class.
PRFs and the seed query are common as well. The expected count of
queries outside the common class is zero.

## Proof

For a layer-three circuit read the low byte, kind and layer using
`Top.packHdr0_fields`. At the single-block classifier, the tag rules out
framing, PRFs, offers and ring queries. The kind rules out both owner
branches. Every remaining possibility at that layer is admitted by
`MaskClasses.inG`. A PRF instead takes its own classifier branch.
Thus `MaskClasses.hG` gives no row. The seed block has first word two
and its row is already computed in the domain proof.

Use the bind rule for `QAll` along the chain, coefficient loop and leaf
walk. For the scan it suffices to assume the query predicate for all
tips and joins, then induct on the fill count, shape, recovery loops
and batch count as in [SignLogKeyScan2752](SignLogKeyScan2752.md).
This works on every branch, so either membership in the static footprint
or a call in the actual trace suffices. The launch-to-top trace inclusion
is a separate machine obligation.
