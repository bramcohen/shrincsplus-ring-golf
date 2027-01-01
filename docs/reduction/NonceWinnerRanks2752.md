# Full rank evidence on the paid winner draw (R.13.7 integration)

With the parameters of winnerEvidence let data be paidOrderedData of
winnerData input d f hb Q and F₀ := offerInputs input f. Fix a readout
u of its rows rs := directRows data hb with finite auxiliary type E.
All statements below refer to these exact rows.

* winnerAgreement u messages : DirectAgreement data hb Q sites back inside u
  follows from offerAgreement at data and orderedAfterCatalog.
* winnerRankEvidence u messages gives RankEvidence for the directCache
  from this agreement with PoolReadout split, identity, shuffle, seed,
  cover, raw, u.index, hb and secret.
* winnerDraw u rep messages rel gives AtDraw rs Q sites back inside for
  nonempty R and ChainReleaseLocal data hb Q sites back inside u, by
  winnerAtDrawOfRelease. A sufficient condition for both that release
  property and an actual UpperRows witness is d.release t = policy for
  every t, with one fixed policy. Use preBasis PoolReadout.raw (fun _ =>
  policy), beforeSource, directRaw and fromColumns.

For the rank claim, given any usable draw and AtPlace, take an offer via
atPlaceOffer. An active cache gives success immediately. For an inactive
one, paidInactiveSuccess and orderedInactive give success. In either case
choose the snapshot. For each slot over its place use lookupAt and observeEq
with this same covered snapshot on both sides. The only vector equality
required is on present ranks, supplied by orderedPhysical. Thus the label
list is precisely the column of the physical vector over the live ranks
if the slot decodes, and empty otherwise. Apply columnRanks to obtain
Extracts for the physical vector. To get RankEvidence use the final-table
calculation of ranksOfOffer up to actualCells, valid independently of
inactivity. Identify the physical zeros by actualZeros, rewrite ring answers
by the destination table and the initial packets by the tuple. This gives
the same Extracts with the grid labels. No claim of full-vector equality
between active ordinary and physical tables is necessary.

The hypotheses do not construct a readout, prove a budget for a release
policy, or supply the remaining population bounds.
