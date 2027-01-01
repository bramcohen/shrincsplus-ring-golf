# Earlier carries under a logged row replacement

## Approach

Fix the outside assignment and tape. Compare two installations
of the same address row. Earlier stages read outside that row,
so their return values can be evaluated on a reference installation.

## Estimate

The comparison is exact. It has no probability cost and needs
no independence assumption on the carry returned by a stage.

## Proof

Both installations preserve the seed and all outside coordinates.
Consequently the prefix hashes agree there. Replay the actual calls
of stage three, then of stage two using the identical stage-three
result, and likewise for stage one. Case analysis on the failure
stage gives the corresponding single-stage failure with the
reference carry.
