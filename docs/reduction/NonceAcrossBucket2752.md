# Traversing a bucket with a synthetic peer

Use the root bucket induction of ReaderPhysicalTraversal2752
with the two exits of ReaderPhysicalSynthetic2752. In bucketExit
replace the original right bank by LocalSeek, Context by ContextFor D
under MenuMoves D and the paired budget by AcrossBudget. Supply
public agreement. The conclusion at the initial list ys and
states l,r is

~~~lean
AcrossBudget x oracle a b l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r)
~~~

For the empty continuation require AcrossWithin x oracle a b i j B
at the returned root states, with the same inputs as bucketExit
and ContextFor D. Prove the conclusion at arbitrary s,t and
suffix xs with Reach from l,r, Held and BucketState. The induction
is on xs. Retain the RootScan at x.h for Reach and the origin
arguments. Its original two ordinary step proofs also give an
OwnerWalkFor x.h oracle at the very same endpoints, bounded by
14. The empty, offer and reload walks likewise use their original
steps at the two hashes.

At nil take the four-step empty walk. Move the evidence and
context by reach and empty. Move the directory and origins along
that same path with the reached left book. RootCarry.exit with
the reached rest, and rootEnd, supply the last two inputs. The
left count is preserved across both walks, which cost at most 18.

At a head take the five-step offer walk, deriving the common
pass and bit from the two lanes. Apply acrossOffer with allowance
L = B+39+40*(slots s-1), at least 84845. Identify rootTree with
the original caller using the height equation. For a hit, take
both offer reads by Evidence.hit and use Origins.onHit with the
left reads. A terminal failure needs no continuation. On resume
use nextWithStep for the 19-step reload and the new state on the
tail. Extend Reach by its next constructor using the rewritten
Done and Resume facts. Apply the induction hypothesis just to
the tail. The reload preserves the decreased count and 18+19
fits 39. Before the offer the left count is positive and unchanged
through the scan. Thus L+5+14 equals B+18+40*slots s. Both credit
terms are carried separately by prependAcross.
