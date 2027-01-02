# CERT.3.2.6.C — exact product split and installed index counts

Use StageCouplingHorizons2752 at d992a26281 and
ConcreteStageCouplingAudit2752 at 8768a0e2a. The supplier types
below are from bundle-0101e at 50533bfea. The construction prices
an already specified stopped entry cylinder.

## Lift the split to the joint sample

Fix a finite physical type X and a finite inhabited auxiliary
type Y. Define
`E' p := E p.1`, `succ' p := succ p.1` and
`cost' p := cost p.1` for p in X × Y. Keep Good on the full
product. Apply `stage_succ_fail_split` to these functions.

For any real integrand f on X, `ex_prod` and `Fintype.expect_const`
give `𝔼 p : X × Y, f p.1 = 𝔼 x : X, f x`. Apply this
identity to the event mass and the full cost integrand.
The three input bounds have their moments on X × Y and their
reference mass on X. Rewrite that mass with this identity to
feed stage_succ_fail_split, then rewrite its result back.
The positivity and pointwise hard cap fields are the same ones
required by the physical split. No goodness predicate on X is
required.

At a fixed cylinder with its carry already fixed, take G on the
enlarged tree coordinates and M on the old offer coordinates.
The product indicator of G(x) and M(y) is the indicator of their
intersection. Factor its expectation by ex_prod and the two
scalar-product identities for Finset.expect. If the G marginal
is at most 1/8192 and the M marginal at most badCap, the
intersection is at most badCap/8192. The proof uses the ordinary
nonnegative indicator means. It applies after the exchange has
been proved uniform, with no conditioning on the realized
number of calls. This supplies the extra failure event for
`hfail_01_of_five_defects` when the stopped-cylinder covers
and the two marginals are available.

## Local old-rank projection and counts

At each site use the order-preserving equivalence
`Fin old ⊕ Fin (new - old) ≃ Fin new`, formed from
finSumFinEquiv and the proof of `old + (new - old) = new`.
Precomposing a word array by this equivalence and restricting
to the two summands is a bijection with the product of old and
added word arrays. The inverse uses Sum.elim after the inverse
index equivalence. This proves that the old array has a
constant number of lifts. Apply the construction at each
site, rather than taking a global prefix of site-major words.
For two sites with old cap one and new cap two, the first two
site-major words are both from the first site, while the old
projection uses one word from each site.

For owner, ShpSite is empty at a tip. At a join its cardinality
is the sum of the two child cardinalities and the two child
caps. OwnerSite adds the root offers. Add the Half and Quarter
bands of CallsDegrees using Fintype.card_prod and card_fin.
The three old totals are 779071, 785439 and 804415.
Each stage-zero width adds 6986 non-offer words from the first
three changed cap levels and 427819 offers.

For HT, TreeSite is empty at a leaf and adds twice the child
cap at each join, so its cardinality is resCoords by induction.
A separate scratch index is Fin w at a leaf of width w and the
disjoint union of the child scratch indices at a join. Thus it
counts only first hashes at double tips. The leaf sums for HT1
and HT2 are 2976 and 4096. HT0 has no scratch. The old totals
are 993926, 1194537 and 1433359. The HT0 expansion adds
2818 non-offer words and 201480 offers. For the last two stages
the installed and old offer limits coincide.

The installed totals are therefore 1213876, 1220244 and
1239220 at the three owner widths, 1198224 at HT0, and the
old totals at HT1 and HT2. These totals exclude embedding
spares and are counts of target ranks. They do not establish
the schedule, distinctness of the associated physical queries,
or the covered failure exits.

## Transfer on a stopped-cylinder partition

Let the physical event E have disjoint coordinate cylinders
`Cyl (S a) (v a)`. Use a common finite inhabited auxiliary
space Y on this event. For any real integrand F on physical
tables times Y, the exact mean of its restriction to E is

    ∑ a, (𝔼 (z,y), F (mergeCyl (S a) (v a) z,y)) *
      (𝔼 g, if Cyl (S a) (v a) g then 1 else 0).

Apply ex_prod to the physical table and auxiliary variable.
For a fixed table, E is constant through the inner mean, so
move its indicator outside. Apply expect_of_disjoint_cyl_partition
to the resulting function of the physical table. Apply
expect_cyl_factor in each summand and combine the two remaining
means by ex_prod. This gives the joint comparison on exactly
the same physical cylinders as before.

Within a cylinder take Y to be an ordinal array times an
embedding spare, and Q to be the unread queries. On triples
(z, words, spare), apply ordinalCoupleEquiv to the first two
coordinates and keep spare fixed. This is a bijection by the
product congruence of equivalences. If a joint integrand F is
pointwise bounded by H evaluated at the exchanged words and
the same spare, compare the means by expect_le_expect and
reindex the latter mean by that equivalence. The remaining
expression is independent of z and its mean is the plain
mean of H on words times spare. In this form F can test
goodness using the auxiliary input and can test failure using
the same coupled array. This is the joint-input extension of
expect_ordinal_coupled_le.

Apply each such comparison inside its cylinder before summing
the nonnegative cylinder weights. The physical replays still
need to supply the partition and the pointwise domination
whose arguments are the actual installed entries, queries
and callbacks.
