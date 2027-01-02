# Propagating the reached hit through the paired search

The old pairBudget gives a physical Prefix and a model good path,
with either two typed endpoints or two retry cuts. A typed endpoint
alone gives no construction history. Introduce pairBudgetFor P by
replacing Typed u on the left successful side with Typed u ∧ P u.
No new condition is imposed on the model or on either failure cut.
The erasure map forgets P. Both prepend and weaken preserve P by
keeping the endpoint fixed.

Use the following success predicate for a search from a,b.

    Hit x a b i :=
      ∃ h A c L s t, h = height x.p ∧ OwnerView x A c L s ∧
        Held a b s t ∧ Roots h c s t ∧ OfferReads x s ∧
        Done x.caller s i (x.h (query s)) ∧ i.getReg .x10 = 1

The same physical offer supplies all fields. At the bucket entrance
both Origins and Evidence are known. For each reached match use
Origins.view, the two reads from Evidence.hit, the roots from
RootScan.offer and the existing Held and answered hypotheses, just
as in SignLogRetainedAtHit2752. The successful continuation of
OfferAgreement.step supplies Typed and P at the very endpoint of
the callback. Rejection and resume retain the original credit
calculation. For resume the recursive call has exactly the same
predicate, including the initial a,b.

The bucket loop may be parameterized by P and a proof of P for
each hit. This proof only needs to be supplied where Origins is
available. Empty buckets pass their existing continuation through
without change to P. The same holds for all move and descent
steps. A capacity miss and a failed head insertion produce retry
cuts, hence require no success proof. At the main rank induction
use Within indexed by the two original seeks a,b and interpret
its budget with P = Hit x a b. At a recursive boundary the rank
decreases as before and the pair of seeks stays fixed. This proves

    Front x d w y u z a b → OrdinaryRows x a → Launch x d w →
      nextBank .ht0 x.v →
      pairBudgetFor (Hit x a b) x.h x.p a b 666311421
        (CYCLE_LIMIT - 33688580).

## Reading the physical success

Take a PaidKept x and nextReady for the owner stage. Use
firstSeeksWithRows once and apply this result. In the typed case
open Hit and apply Front.keptHead and OwnerView.writeTable as in
the reached-hit note. The result SelectedAt is at i itself. The
physical path there is the concatenation of Front.pre, Front.left
and the left Prefix in the budget. In the retry case the model
path extends by the owner cut to an unissued stop within the
cycle bound, exactly as in ownerBodyFromPair. A successful model
owner therefore excludes this case. Thus a model success supplies

    ∃ i, CapIssue.Arrived u x.h i ∧
      CapIssue.SelectedAt x.entry x.h x.m
        (CapIssue.packetKey x.h x.roots) x.n i.

This eliminates the bucket, cache, directory, hit and endpoint
premises at the owner entry. Erasure recovers the budget used by
the independent termination proof.
