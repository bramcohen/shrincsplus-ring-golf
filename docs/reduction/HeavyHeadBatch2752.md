# Constructing the mixed family from ranked physical marker lists

Use J for the sites of large first markers, x for their arc coordinates.
For each eligible set S fix a large list with that set of entries and
a set A of corresponding ranked sites in J mapping bijectively to S.
Each allowed small vector p of length k gives the pair consisting of
this list and List.ofFn p. Require the footprint intersection with J
to be A, and the complement to be indexed bijectively by the k
places with the stated physical locations. The footprint therefore
has cardinality |S|+k. It suffices that these pairs cover the chosen
codes. All sites with the same age in A must be ordered consistently
across small vectors for the common ranked set A.

Take E to be the sites of J with non-interior arc. Give them the
reciprocal discount surcharge(x), and give every other site unit
multiplier. The product over the footprint is exactly Family.premium S
by injectivity and restriction to the retained arcs. The remaining
large donors are A minus E. Enumerate those sites in any fixed order
and use their x values for the Large.Menu. Each is interior and
belongs to S. The direct sites inject into the retained subset of S,
which is minimal by restriction and contained in the direct table.
This supplies the direct geometry from the common physical placements
and the two destination conditions.

Induction on the small list length gives the exact coefficient as
the product of the intersection weights divided by the product of
c−8j over j<k, with natural subtraction. At the step remove the
first position and shift the product by one, replacing c by c−8.
The identity uses total rational division and remains valid at a
zero denominator. Combining with the previous two equalities gives
the scale in HeavyHeadLevels with equality. This constructs the
Small.Lists data and all the family charges while retaining the
actual chronological rank in the physical site type.
