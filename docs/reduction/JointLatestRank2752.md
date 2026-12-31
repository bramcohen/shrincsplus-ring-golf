# Which last record is invariant? (prefix)

At a live extension g with y ∈ S, compare the chronological
rank date*N+tie and JointPrefixRank.ordinal. For any x,z in S
with g x = g z the strict comparisons agree. Assume distinct
equal-date occurrences have different labels and whenever the
earlier of two dates in one block moves past the later occurrence,
the two records are Framed on their actual labels. Different dates
in different blocks are ordered by the block index. In one block
the only possible reversal has the earlier moved and the later
unmoved. Framed.distinct excludes equal labels in that case
because the date difference is at most three. Ties on this fibre
are identical by hypothesis.

Let r and t be any ranks agreeing on strict comparisons in that
fibre, and assume t is injective on S. Then
latest S r y g (g y) = latest S t y g (g y). If the left side
is none, transfer the absence of an earlier occurrence by
latest_none. If it is some x, transfer latest_spec, including the
no-intermediate test for every z with g z = g y. Apply latest_eq.
Thus the moved prefix f can be used by latest_agrees at g y.

This is false for arbitrary lookup labels. With j=1, take y at
date 9 with slot 8 and label A, and a birth x at date 11 with
label B. The chronological lookup for B at y is none, while
the moved lookup returns x. This does not contradict the
per-label preservation of prescriptions. Use the transfer for
the hit of Seeded only. Its allow sum still uses the moved prefix.
