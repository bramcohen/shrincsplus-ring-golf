# Sampling one stage inside a refreshed table

## Approach

For a fixed history and digest, view the comparison frame as a
function of the painted table. Its tape is fixed at the new digest.
Allow the placement for each stage to depend on that painted table,
subject to stability when replacing its own entries. The placement
must miss the locked coordinates.

## Estimate

A local row for every possible outside table bounds the stage event
by its share. Even if the four placements overlap, summing the shares
still bounds the probability of their union.

## Proof

Pull the placement back to a choice on the raw redraw by first painting
the locked coordinates. Changing raw entries only in the chosen block
changes painted entries only there, so the pulled-back placement is
stable. Painting after installation agrees with installation after
painting. At a selected coordinate both give the new answer because
the coordinate is unlocked. Elsewhere both give the painted value.
Thus for any old redraw the inner law is exactly the law on the fresh
block required by the local row. Apply the exchange lemma separately
to each stage and transport actual retry coverage to the raw redraw.
The disjointness check includes the base, seed and every failed foot.
