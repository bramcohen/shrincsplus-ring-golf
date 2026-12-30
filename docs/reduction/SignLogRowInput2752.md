# Physical first-pass inputs for the failure-log signer

## Approach

Use the reached-region lock of the logged history. At the current
place choose the whole region of each eligible index as the row and
install its values by the subtype inclusion. Measure the first pass
only at digests selected by the physical filter.

## Estimate

The installation is an injection on an unlocked region. No row
probability changes. Each selected row uses the unchanged first-pass
estimate, hence the retry bound uses the zero-history ceiling.

## Proof

Disjointness of different addresses and separation of common data
and the seed imply the fresh region is unlocked. Use its inclusion
as the placement for a local event that the visit stops at that
index. A failure at an eligible stage witnesses this event on the
painted table. This supplies all fields needed by the physical
retry-rate theorem. The conclusion applies at the initial state of
the failure-log submission and leaves the per-stage simulation
explicit.
