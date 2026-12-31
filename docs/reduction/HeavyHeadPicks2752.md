# Reuse of first picks for joint head pricing

For every allowed pair b = (xs,ys) use a bijection e from Pick xs ys
to its footprint. Require the actual first role and frame pin at
each pick. The precise hypotheses are Fits.roles and Fits.frames in
HeavyHeadPicks2752.lean, lines 37–40. HeavySlotTransport2752.md
describes the representative argument. All Lean references here
use src/ on bramcohen/astra-w20-heavy at
`aa5d12e5ad2777f3b95c7c49684725282de264ec`.
Assume Enumerated xs and inside on all members of ys.

## Local consequences

The frame and the view have the same reverse flag and sibling
coordinate. For the latter, cast the natural remainder modulo 2049
to the integer remainder of the same nonnegative expression.
Therefore large picks satisfy Shows at their own arcs. Small picks
satisfy Located at their small ages because inside casts to both
strict integer inequalities. Every point is rooted at the first
slot. A FirstRank witness proves Numbered. Indeed D restricted
to the footprint is the composite of the inverse pick bijection,
the rank equivalence, and the inclusion of Fin n into the naturals.
The footprint cardinality is n by the first bijection, so the range
is precisely range n.

## Split the footprint

Let J contain exactly the large picks within each footprint, and
let x read the arc of each large pick. Restriction of e to small
indices gives a bijection onto footprint minus J. Injectivity follows
from e. For surjectivity invert e and exclude the large summand by
membership. On footprint intersect J the image under x equals the
large list's set by the same argument. Injectivity there follows
from list nodup and equality of indices. These facts do not require
different pairs to have disjoint footprints.

## Bundle

Assume the large part of a footprint depends only on xs, and the
small length is n(xs), zero when there are no gaps. Use as set family
the image of the allowed pairs under xs.toFinset. Use ordered S as
the list for S. HeavyHeadPrivate recovers the original list for
each member, giving minimality and validity as well. Use as F(S)
all functions on Fin n(ordered S) whose list gives an allowed pair.
Every list of the required length is of this form by ofFn_get.
For each such function the preceding small bijection transports
along length_ofFn and get_ofFn. This constructs Bundle with the
same physical view and copies as the schedule.

For triples with empty small lists the large part is the entire
footprint. Its cardinality is three by the pick bijection. The
image lies in the early pool by Large.Direct.triple_sub
(Uniform2752InteriorBandTripleCaps.lean, line 22). In detail,
Three.supported gives xs ∈ T and T ⊆ triples supplies the membership
needed for xs.toFinset ⊆ early. See direct_three in
HeavyHeadPickTriple2752.lean. Minimality, injectivity
and Shows above give DirectSites with unit premium. Thus both
branches can use one family of physical picks.

## Inputs and consequences

For each b ∈ B.choices, Uniform.length and Uniform.zero in
HeavyHeadPickLot2752.lean require b.2.length = n b.1 and
(gaps b.1.toFinset).card = 0 → n b.1 = 0, respectively.
The second is an input even if the first holds. For the triple
branch, Picks.three in the same file takes support and emptiness
as inputs. Applying three_size to the lot bijection, its Fits
witness, emptiness and membership in triples yields Three.size.
The three fields of Three are in HeavyHeadThree2752.lean.
