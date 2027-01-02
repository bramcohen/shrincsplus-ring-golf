# Exact outcome test for using the decoded frame in the measured service

At a message frame the measured reference's word equals the snapshot's
ordinary completion word. The coefficient installation leaves the
frame address untouched because the frame tag is three and the
coefficient tag is one. Thus for a fixed frame (k), the signing
digest and the posterior frame decoder are applied to the same
full word (w). The top pair of the signing row is also the
clean posterior carry pair by `ReaderSnapshotFrameCarry2752`.

On this common word, the signing digest returns either none or
`some w.toFin`. It is present exactly when `pick` at the
signing pair returns a place satisfying `held accepted`.
The posterior `decoderP` also returns only none or
`some w.toFin`: its strong and usable-but-not-strong cases are
screens on `numberOf w`, with the inactive case returning none.
Therefore for this frame the two outcomes are equal if and only
if their presence values agree. This isolates the missing guard
comparison without introducing an equality of different game
representations or using equality of outcome distributions.

For a live decoded slot the signing row's shell contains precisely
its decoded candidate table. If the two presence values agree at
the frame, select the candidate at the signing digest outcome.
It is then the same selected candidate as in the posterior
pointwise support theorem and returns the original frame word.
The proposition only needs the guard equality at the frame being
read.

The guard equality is substantive. A two-word example has decoder
output `some 0` at word zero and none at word one. If the observed
word is zero, the posterior fixes the candidate at `some 0` to
zero and at none to one. A service whose guard chooses none reads
one. Therefore the posterior source law cannot justify reading
the candidate with an arbitrary service outcome.
