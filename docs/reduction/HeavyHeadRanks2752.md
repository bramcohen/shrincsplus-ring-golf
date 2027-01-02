# The first root as a sum over ordered witnesses

Fix the trial used to price the book. Write U(b) for the footprint of a
chosen pair b of large and small lists. The first-site names in this
footprint include their position in the chronological ordering *within
this pair*, with ties resolved as in the recording order. Equal physical
sites in different choices may therefore have different names. The
layout forgets the position when taking a role or evaluating geometry.
The first slot selects just one pair, so position copies do not multiply
the number of choices. Only ordinary slots use the ordinary site
enumeration. Within a pair retain one name per selected place.

Use D(x) equal to that position, starting at zero. This is the number
of exclusions justified by the preceding first records. On U(b), D is
a bijection to the range of its cardinality. If the gross quote of
every member is at most r, the clipped price P satisfies

    2048 P(x) ≤ max (r - D(x)) 0.

Taking products and changing variables along the bijection gives
Model.falling r 2048 |U(b)| as an upper bound, including the case of
a zero factor. The argument only needs the bijection separately for
each pair. No single order on the union of the footprints is needed.

For a direct set E, reciprocal discounts a ≥ 1 and fixed residual
heads W, use the multiplier

    F(U) = product_U a · residual a (U \\ E) W.

It is nonnegative by the reduced edge formula. Extend the monomial sum
to all subsets by zero, and regroup the coefficient by pair using
Codes.regroup. The result is exactly the sum over b of its original
coefficient times product_U P times F(U). This works even when several
pairs have the same U. Substitute the falling bound term by term.
Also every nonzero monomial comes from some pair, so the direct cap
can be checked on pairs too. Thus the two inputs of Head.joint reduce
to the direct sum on each chosen pair and the falling-weighted residual
sum over ordered pairs for each W. The latter still uses injections,
as required for the small-place falling multiplier in section 6.
