# Common tree index of paired requests

## Approach

A lower call reads its tree index from the packed position. Compare only
the upper coordinates shared by the two places.

## Estimate

The shifts remove 28, 19 or 9 bits at HT2, HT1 or HT0 respectively.
No extra execution is needed.

## Proof

Use the decoded fields and request frame to express each packed word as
the position of its place. Shift by the layer constant and use the finite
coordinate bounds to discard the lower digits. Apply the equality to
the representative and selected places at each of the three layers.
