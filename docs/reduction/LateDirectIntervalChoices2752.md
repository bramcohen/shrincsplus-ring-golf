# RP-2. Keep the degree choice fixed across a row

The common-degree proof can use either one
maximum per successor coordinate or one affine
option per compatible degree. Both use the
largest-degree coefficient vector. The second
option preserves the correlation between
successors that came from the same degree
and can be tighter.

Fix a source state and an interval [a,N].
Use the positive normalized coefficients at
N, with the exact denominator. For each
compatible degree n, build one choice using
the exact next-state map at n and an invoice
constant valid at n. Omit a low total grade
d when d exceeds that degree's rate-list
length or fails its cut. Otherwise the index
could fail the degree-n count invariant.
For the shaped fine states that length is
n−k−x. In age one use y = 0 and
min(1,z)+(z−1) = z. In ages two and three
the two cohorts contribute y+z and the
ordinary tail contributes n−k−x−y−z.
The pooled length is n−k.

For an admitted total d, combine the
largest-degree coefficients over all e
with e+l = d. Every such term has the same
given successor for fixed output coordinates.
An e that has zero coefficient at degree n
can contribute more at N without enlarging
the needed successor set. Thus one grouped
coefficient vector serves every compatible
degree and only the grade mask and the
destination map change.

For a fixed compatible n the normalized
schedule extension bounds each original
coefficient by the corresponding coefficient
at N. Apply the induction hypothesis to the
actual successors at n. This proves the
local comparison using the one choice for n.
Since the checker verifies every choice, it
covers the whole interval. If the same upper
invoice constant is used in both variants,
maximizing the entire affine value over n
is bounded by adding the separate maxima
of its nonnegative terms. The opposite
inequality fails when the maximizing
degrees differ between terms.

A common vector can be generated before
evaluating any of the choices. Terms with
the same covered successor and coefficient
in every compatible degree contribute
one shared constant sum to those evaluations.
Only the remaining terms need a
degree-specific destination lookup. Keep the
width at the two opening blocks, and use
sharedWidth at the later blocks.

## Encoding coordinate maxima if preferred

The cheaper variant can represent each
coordinate maximum as a helper state in
BellmanEnvelope2752. Place that helper
after the actual states of the next page
and before the earlier-page rows that use
it. It has a weight-one option for each
compatible destination and a zero case for
an empty set. This proves the same bound
as a finite maximum computed from the
candidate page. The next page itself must
be certified first. Either variant
preserves the same decreasing state
order and uses only the active support.

## First interval control

A concrete paper control is degrees 7
and 8 at each installed width, retaining
the late invoices and certifying the
block-eight frontier. Check the two
original root numerators for each width.
A single-degree check at either endpoint
supplies a control for recurrence cost
and arithmetic tightness. Record the
union's positive support, the fraction
of degree-dependent destinations, the
largest integer width and any frontier
fallback work. The grouped checker only
earns a source cut when it supplies
Six.verified without the earlier frames.
No numerical feasibility or packed
saving is assumed here.
