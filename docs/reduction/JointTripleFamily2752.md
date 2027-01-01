# Triple payment from the indexed family (6.2.2.12)

Fix a family g, target w, a near age j and earliest threshold a.
Let x map request indices to arcs. Require x to be injective on
the union of first marker sets. For each first marker set m require
unit coefficient, indexed coordinates, minimality and a list xs(m)
in classLists a j whose set is exactly m.image x.

Then under the layout Hyp, for any right roots D, front F and c,e,
the frame has Payment at triple = true with price
firstPrice F.early F.late c e and fee

    (upperRef q (F.rate c e) a true K)[j.val+1] / SCALE

using the default zero outside the row. This is a per-class result.

For each valid first monomial, Family.markers_of gives membership in
the marker family. The image has cardinality three by checking the
three distinct lists. The injection therefore gives m.card = 3.
If two lists agree then the images agree. Every member of one
monomial has a preimage of its arc in the other. Both indices
lie in the union, hence they agree. Reversing the inclusion gives
equality, proving list injectivity on valid monomials. Injection
only within each set would be insufficient. Two disjoint copies of
the same three arcs would each pay the same row.

Apply Family.triple with the same images and indexed data. Unfold
baseCost, substitute coefficient one and B = 2048, and use firstRate.
The remaining sum is tripleRow for the injection just proved.
