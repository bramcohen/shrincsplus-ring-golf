# Key loss in the two-pass HT3 model at 2,752

The endpoint is `Alias29.U2752.LostBound.keygenTie_lost_bound sk`
in [LostBound](../../src/Top2752LostBound.lean). It gives the
[Top loss](SignLogTopLoss2752.md) estimate 717/2¹⁴² for every
secret key. Its event uses the actual `KeygenTie.plan.lost` before
fallback. This accounts for one shared key event. The signer
failure probability and machine simulation are separate.

## Proof dependencies

1. [RecoveryValid](../../src/Top2752RecoveryValid.lean) proves
   validity of recovery picks and the combined search.
2. [RecoveryConfluence](../../src/Top2752RecoveryConfluence.lean)
   proves that completing any reachable retry gives the same entries,
   complete lengths, usable positions and root selection as completing
   from scratch. The query and prefilter lists for a pair of children
   are determined before exposing their own responses.
3. [RecoveryDedup](../../src/Top2752RecoveryDedup.lean) realizes the
   optional [Pass](../../src/Uniform2752TopPairs.lean) construction.
   Deduplication is by producing query. At selected positions the
   singleton test on full values is preserved. This allows raw queries
   to repeat outside those positions.
4. [LostBound](../../src/Top2752LostBound.lean) enlarges the footprint,
   constructs the 411 draws, proves alignment and applies
   `Pass.emptyRoot` in `onMiss_lost`. The generic
   [plan bound](../../src/Uniform2752TopKey.lean) gives the estimate.
   The direct and split evidence constructors use the same bound.

## Cost of heap coverage

In `root_nodes_cover`, concatenate the two lists of heap nodes.
[ScanBlocks](../../src/Top2752ScanBlocks.lean) proves that the
concatenation is duplicate free and lies in the interval [2,824).
Its length reduces to 822. The finite set therefore equals the whole
interval by containment and cardinality. The kernel decision computes
one length. Every membership conclusion then follows from that equality.
There is no change to the scan or to its oracle call count.
