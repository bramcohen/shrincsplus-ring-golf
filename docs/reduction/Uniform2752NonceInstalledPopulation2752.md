# R.13.7 on one installed grid

Use the binders of inverseRankEvidence, one back and one readout u.
Put W = inverseOrdered a Q input d f policy, rs = directRows W hb,
B = installedDraw rs Q sites back, tr = runTrial rs Q sites back inside,
π = Physical.projection from u.index and PoolReadout.secret, and
Kc = Population.places π (marked π (clearIssue tr)). Let X be
LinkReadout.Experiments indexed by Rows × Tables at N = Q−6.
Assume N ≤ 2^127 and the unusable cardinality identity at ε, as
supplied by the concrete population count.

The statement grid_population_residuals is the conjunction of
the first conclusion of countedPopulation, the conclusion of
WalkGates.drawCharge_at for each exterior ω, and the conclusion of
Experiments.bound for X.event B.usable.

Use inverseIssued, inverseAgreement and inverseRankEvidence without
changing the back. Set the upper basis to preBasis on raw and the
release policy at raw and tape. Use inverseUpper at u. With the
direct cache of this agreement, the first projection of
countedPopulation is exactly the desired I bound. Its aggregate
second projection is insufficient for a fixed ω.

For each ω use cacheOfSupplier on this upper basis and cache,
then cacheGrid with directScan, the physical destination at u.index,
u.destinationAt, u.secretAt, u.commonCoins and the issued proof.
Apply runCopy on that grid to produce all CopyData, then
WalkGates.drawCharge_at at ω. The marked set in this proof uses
the very same π and tr. In particular an unusable ω retains the
indicator term in this pointwise inequality.

Finally use X.bound at the full LocalPool, whose space is the carrier
of rs, before exchange. The event already contains the usability gate.
This last claim is about the explicit link event, with no hypothesis
about the mass of that event. Identifying the experiments with the
selected verifier path is separate from this conjunction.
