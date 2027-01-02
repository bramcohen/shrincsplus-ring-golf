# Failure memory identifies the recorded addresses, not the original places

Two `Both` witnesses at a single machine state need not have equal
histories. Take the singleton third-stage histories of
`p = (0,0,0,0)` and `q = (0,1,0,0)`. They differ in their recorded
place, but set the same third-coordinate byte, no second-coordinate
bits, and no log keys. Their lengths also agree. Thus comparing a
native failure history with the choice `fsAt` must not use equality
of the original lists. Even the raw stratum of the probe place `p`
differs, though that place is excluded by both histories.

The following relation is recoverable from the common memory. If
`Both fs t` and `Both gs t`, then for every `f ∈ fs` there is
`g ∈ gs` with
`g.2 = f.2` and `PhysSelect.addrEq f.2 f.1 g.1`.
It also holds with the histories reversed.

For a third-stage record, apply the bitmap byte equation at `f.1`.
The bit must be set under both interpretations of the common memory,
which gives the corresponding third-stage record with the same top
coordinate. For a second-stage record, the bit equation gives the
same implication with the same suffix coordinate. For the two log
cases, membership of a branch or leaf key is equivalent to the same
bounded physical key search by `Keys.found`. The physical search
uses only the common state, so branch or leaf membership transfers.
Use `Keys.branch_mem` or `Keys.leaf_mem` to recover a record with
the same failure address.

Rank the failures as Owner 0, first 1, second 2 and third 3, matching
the paid row addresses in `TargetStages.addr`. A native tape that fails
at row `r` can include calls only in rows of number at least `r`.
For a record `f` and visited row `l ≥ r`, replace the record by the
corresponding `g` from the chosen history. Equality at the failing
address implies equality at every visited ancestor address. At row 0
full-place equality suffices. At row 1 the branch equality suffices,
or follows from a matching leaf at failure. At row 2 it follows
from the branch or leaf equality or is the failure equality itself.
At row 3 the ancestor top equality follows in all four cases.
Therefore permissions for the actual visited rows remain valid after
changing a history witness to the canonical `fsAt`.

This is the exact transfer needed by a historical tape induction at
a canonical cut. It preserves addressed visits even though the memory
does not specify the complete original places or the order of
bitmap-only records.
