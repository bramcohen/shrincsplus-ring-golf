# Recording slot choices once and recovering the donor ports

Use the physical source from Uniform2752InteriorParamPlace at
5efba78c4 and the case menus of [InteriorCaseMenu](InteriorCaseMenu2752.md).
The following supplies the uniqueness and port arguments for
[InteriorHistory](InteriorHistory2752.md) §§1 and 5. Fix one case and
trace, initial subset, ordered guard offsets, block strings and the
target coordinates used to specify the history. In particular fix the
actual masks before freeing any slot, the near alternative including
whether there is a compulsory arrival, the ordered extra dates and
lengths, and token divergences. Only keep strings consistent with a
positive draw. The target coordinates are summation indices in the
draw estimate, not additional independent costs.

## Ordinary sites

Use the disjoint union, tagged by root t, of two singletons D,O and
marker coordinates. For t<36 the latter are GridKey = Fin 8 × Fin 129.
For t≥36 use the union of the finite forest terms at that root.
Use only keys appearing in some supported term. In particular at
t<j only D and O occur. This is a statement about the entire set of
possible sites at a root. Do not attach an extra copy of a marker
for each term in which it occurs. There is a separate site for each
ordered first position, each extra position and each guard position.

At a fixed t, j, freed-slot status and unresolved bit determine
whether the choice must be unit, by [slotMass](../../src/Uniform2752InteriorJointSlot.lean).
In that case omit the root. Otherwise the tags D and O distinguish
the singleton choices. In the remaining case t<36 determines
earlyPoly versus lateTree. Read the marker set back by projecting
each site to its marker coordinate. This recovers the term by set
extensionality, even for the empty marker set since unit has already
been excluded. The earlyCoeff sum over representing polynomial
entries is already a coefficient. Those entries are not additional
choices of a description. The term of five markers at t=41 therefore
has exactly five such sites and needs no injection into Fin 4.

## A code with no duplicate histories

The histogram of draws is indexed by records, not by witnesses
of realizability. Take a record to be the tuple

    (root terms, labels restricted to their union and the unrooted sites).

Concretely extend labels by 0 : Fin q outside this union (q≥4).
The first term uses the injection of FirstLists.Encoding, with
disjoint large-set indices and ordered small positions. The first
term therefore determines the large set and the ordered small
tuple. On triples the small tuple is empty. Use actualLabels at
each large, small or ordinary request to select the least occupying
label. Store these labels in the record, including at late markers.
Use the actual ordered labels for extras and guard positions.
The compulsory label, if present, is the least label at the
unique retained near arc, by placement. Its date is prescribed.
If two occurrences have the same helper, their sites still specify
two coordinates. Equal values at different coordinates do not merge
coordinates.

For a fixed string and exterior data the record recovers every
field of [Desc](../../src/Uniform2752InteriorJointDesc.lean).
Date and triple are case data. Initial centers are supplied outside.
Block centers and exits are determined by the token runs. The masks
and near alternative come from the string. Compulsory arrival,
large arcs, small sequence and ordinary choices were recovered
above. Read the extras at each date and guard permutation from
the corresponding ordered sites. InjTuple equality follows from
length and coordinate equality plus proof irrelevance. Finally
placement is plain or an update to its free, nearCase and forced
fields, so the legacy siteWitness is constantly none. It need
not be reconstructed from four coordinates. This proves that
two positive descriptions giving the same record agree. For
Histories.unique, equality of terms identifies the two domains
of present sites and agreement on them identifies the padded
label functions. Extensionality gives record equality directly.

For each draw let g(record) be the sum of the contributing
description masses that encode to that record, zero elsewhere.
Finite fibre summation recovers splitDraw exactly. Each fibre is
empty or singleton, and the singleton's mass is DrawData.weight
by [mass_fill](../../src/Uniform2752InteriorJointPaths.lean).
Thus the positive prescription estimate for one record does not
need a further multiplicity. If target coordinates are still being
averaged, carry out this argument separately on each fixed target
slice before summing over it. When several targets give the same
record, their draw sets are disjoint. Uniformity of a price used
to eliminate that average is a separate requirement.

Suppression changes only the incoming charge at a destination,
never the record or its labels. Distinct subsets of charged edges
are summands in the expansion of a record's product. They do not
give additional records. A guard permutation differing at a
position changes the label there. The factorial from orderMass
appears once.

## Injective ports

Take a donating ordinary root t<36. On sitesOf t map D to
Sum.inl false, O to Sum.inl true, and marker p to Sum.inr p.
Extend arbitrarily outside sitesOf t. The map is injective on that
set by disjointness of the constructors and uniqueness of marker
coordinates at one root. In particular injectivity is into
[Port](../../src/Uniform2752InteriorBandGross.lean), before
applying the many-to-one slot price index. The singleton cases
of Represents are definitional. For any marker p, membership in
a supported earlyPoly implies p lies in Grid.occupied. The
present conjunct gives validity, hence p.2.val ≤ 2^p.1.val.
The frame reverse bit is false by placement. Substituting
[Target.position](../../src/Uniform2752InteriorBandTargetSite.lean)
for the role marker t p.1 at coordinate p.2.val, point_same gives
exactly the final congruence of Fanout.Shows with origin w t.
Hence Represents holds for every such site at once.

For an earlier block a=t/4 with 1≤b−a≤3, at boundary b the bit
at position b−a−1 of the flag is sideBit a. This follows by
iterating f ↦ (2f+sideBit) mod 8, keeping only the last three
bits. The original mask has bit t%4 set since t is active. It
differs from the quiet mask, which is zero or has only the bit
of j≠t. As t<36, sideBit a is one. This proves enabled b f t.
For the same block or older lags its defining implication is
vacuous. The separate requirement t<m uses the earlier-root
ordering in InteriorHistory §5. At and beyond 36 there is no
positive ordinary transport lag to a site of date ≤45, with
the guard date 44 and guard minimum lag 9. Thus the five-marker
example never consumes a donor port. This does not drop any
late term from the occurrence sum.

The construction changes no coefficients or ceilings. Estimate
8–18 kB for record injectivity and ports once the typed history
encoding is present. The vector bound on donors, realization of
each ordered first list and block weight inequalities are separate
premises.
