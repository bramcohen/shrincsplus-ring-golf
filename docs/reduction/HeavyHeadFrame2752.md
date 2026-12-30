# First-site edges through slot 35

The older Frame.Shows.edge proof uses the cutoff 27 only to force a
guard destination to have offset at least ten. Keep the guard at nine
instead. For a first site of age i sending an eligible edge, let n
be the destination date minus the first slot. Then

    i + 2 ≤ n ≤ i + 11,   n ≥ 9 on guards,   n ≥ 10 otherwise.

The first inequality is the strict increase of dates. In particular
the lag n−1−i is positive even at nine. Apply Columns.transfer to the
oriented position and lift the resulting reach interval with exponent
(n−2−i)+1. This supplies Direct.Hit, and substitution in the excess
formula gives exactly raw n x for the arc x. The upper inequality
places all these edges within the billed interval ending at 19.

Restrict the direct subset of a chosen footprint to nonzero edges.
Its arc image remains minimal, and injectivity on this footprint
rewrites the reduced sum as the sum of raw prices divided by the
reciprocal discounts and by 2048. For ordinary destinations the
oriented residue at ten lies in [1536,2048]. For guards the residue
at nine lies in [256,511]+[512,1537]. These are the only two residue
premises. Apply direct_sum or triple_sum in the ordinary case and
Guard.mixed or Guard.triples_bound in the guard case. Use zero
outside the respective billed interval since the restricted set is
empty there. Separate the direct and interior numerators before
division so their sum agrees exactly with Ledger.first.

On triples the ordered small list is empty. Each retained pair has
coefficient one and three positions. The sum from HeavyHeadRanks
with unit multiplier is therefore the number of choices times the
third falling price. For a fixed tag, projection to large lists is
injective into the supported triples of that tag. This suffices for
Head.triple with the supported count, including the empty family.
