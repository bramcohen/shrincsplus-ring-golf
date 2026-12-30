# Paying a central exit using a complete earlier block

Fix the ordered slots and the history. At a destination slot of date s
and for a particular helper, maximize over zero and the following finite
list. For each turn t < 44 at which this helper is central and leaves
the center on its next step, include the delta of the leg from that
next site at t+1 to the destination. No last-visit test is needed in
this maximum. It bounds the delta for any particular central release.
If nonzero, it has a physical witness at a single turn for this helper,
which is exactly the input of central_budget. That lemma charges at
most once per helper, including at the guard where two lags can contribute.

Why is the maximum fixed by the prefix? Consider two positive rows whose
partial name vectors agree strictly before this destination. Transfer a
nonzero witness from the first row to the second. By central_release and
release_low the lag is at least nine, so t+10 ≤ s. Thus the block z=t/4
ends at or before t+4 < s. Every ordinary entry in blocks through z is
strictly earlier. Any forced entry there has its marker slot strictly
earlier too. Their names agree by decoding the common prefix. Starting
from S, Carry.past gives the same incoming set at z. Its sorted listing,
the ordinary names and the forced set give equal lane names at z.

The first row's center at t pulls back to a lane which reads the local
coordinate t%4. The same lane on the second row has the same read set.
By the meeting interval and the prescribed directions the helper is
central there too and uses the same bit. The target site and next site
agree by their common core. Hence the helper's next site agrees and is
off center. The destination site is fixed in the layout, so the leg
delta is unchanged. Transfer in both directions proves equality of costs.

For an immediate near exit, use its marker date and recorded direction.
A nonzero delta again forces the marker slot strictly earlier, hence fixes
the helper name. Its site is the common translated marker point. Thus
its next site is the same in both rows. Use the immediate term only in
the non-joining case of the near split. In that case its possible helper
is unique and near_sum applies.
