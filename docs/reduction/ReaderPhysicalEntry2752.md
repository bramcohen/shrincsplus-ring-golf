# Locality of the model start under a change at a different leaf

Suppose two Paid records x and y have the same key, message,
upward index and place. Let p differ from x.p and suppose the
two tables agree at every q with row2752 q ≠ some (.leaf p).
Assume x has a ReturnedOffer. Then

```lean
theorem modelEntryAway (out : ReturnedOffer x v t)
    (key : x.sk = y.sk) (message : x.m = y.m)
    (idx : x.i = y.i) (place : x.p = y.p)
    (same : ∀ q, Away p q → x.h q = y.h q) :
    modelEntry x = modelEntry y
```

The entry equality itself does not need p ≠ x.p. Startup requests
have no row by Started.commonCalls. Apply eval_on_calls before
any other comparisons. The salt seed has no row by seed_row.
Substitute that reply into Loop.baseOf and the index query. The
index is exactly a framed message by tailLoaded and nonce_index,
using x.scan.live for the upward bound. Hence framedAway applies
and the two digest answers coincide.

The three upper results can be compared on the original machine
without replacing it by a restricted program. launchVisit gives
cleanliness for each reached stage. RingCut.facts gives both
earlier successes, enabling the second and third cleanliness
statements. For each stage apply eval_on_calls on x.h. Its
permitted addresses are respectively top, suffix and branch,
each inconsistent with leaf p. For the second and third stage
rewrite the preceding returned target before comparing the
computations. This proves equality of the HT0 target. Substitute
all five arguments of ownerStart to obtain the desired equality.

Apply this to the model trace from ReaderPhysicalPaired2752.
Every request q in this trace is permitted at leaf x.p, hence
away from p if p ≠ x.p. For two such readings use the identical
model entry and agreement on the left trace to conclude equality
of the two control projections by controlOfModel. This requires
the two readings to come from the stated Paid records. It does
not assume that arbitrary choices in matchesAt share their key,
message or upward index.
