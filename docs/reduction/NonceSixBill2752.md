# Suffix billing on the same reader atom (R.12.3–5 support)

For a ReaderLeaf p write p' for the update replacing only its desk
by SixBids.shrink p.desk. For any Programs pg at the leaf's size,
adversary a, q, game g and u : ReaderAtom q put

    s = p.physical.tag pg a q
    t = p'.physical.tag pg a q

Assume Priced p.desk.quote. Then s.rateSum g u ≤ t.rateSum g u
and s.marked g u ↔ t.marked g u. Both claims use the same u,
even for q < 4, and no PrefixBudget. In particular simultaneous
lower bounds and positive mark implications survive one replacement
on the leaf, uniformly for all its copies.

Indeed s.player and t.player agree by reduction. The policy projection
used there is x alone, the channels use the unchanged panel and the
encoded tree uses the same coins and pk. Thus terminalCore and cleanCore
agree. For the same reason revisedExt sees identical x, tree and
responding channel. Use v = s.launches u.2.2 (s.cleanCore g u),
which is also the new snapshot stream by reduction. Apply
SixBids.suffix_ok with padding, v, Desk.labels and u.2.2 to the proof
SixBids.seed of pointwise improvement. The tick projections reduce
to the two choices in that comparison, including the appended
four-step offset through Suffix.idx. Its fee inequality is the
desired rateSum comparison, and the existential equivalence is exactly
the suffixHit equivalence. The signal disjunct uses the unchanged
terminal core. Finally apply ServiceTag.charge_bill with transitivity
and the forward implication to obtain the original lower charge
against the new bill. This only addresses positive marking and fee
lower bounds. It gives no equality of bills.
