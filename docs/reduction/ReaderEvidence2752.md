# Reader evidence by revision

This source audit separates the paper interfaces from declarations
at three snapshots. The numbers are source lines. No change to the
stage of any Lean file follows from finding its declaration.

## Lookup and route

Use bramcohen/astra-w22-nonce at 9882a9262b for these locations.

| File under src | Definition or result | Application |
|---|---|---|
| ReaderPhysicalSuccess2752.lean | HasOffer 44, FirstTrial 97 | 4.2.3.2 and 4.5.1 |
| ReaderPhysicalTrial2752.lean | Shot 20, shot_iff 32 | The equivalence requires the position equality |
| ReaderPhysicalHit2752.lean | sameOwnerEnd 15 | 4.5.3.1.1 |
| ReaderInstalledRunGrid2752.lean | activeTop 50 | 4.5.4 |
| Uniform2752NoncePoolIndex.lean | destinationAt 90 | Uniform2752NoncePoolCount.lean 82 uses this result |
| ReaderInstalledSource2752.lean | Attached.full 49 | 4.5.3.1 |
| SignLogInstalledGridCarrier2752.lean | swapCells 36, fullGate 91, Template.link 135, Template.decode 144 | 4.5.3.1 |

ReaderSupply2752.lean 124 proves equality of two equal-length suffixes
of a list. That statement alone gives no equality of two service runs.
Use the projection calculation in ReaderSuffixCharges2752 §1 for
the latter. For 4.5.6 use bramcohen/astra-w21-measure at 192e02676,
specifically ReaderInstalledCatalogGrid2752.catalogLookup at 51,
ReaderInstalledLookupGrid2752.routeRows at 49, ReaderInstalledRoute2752
table at 65 and ReaderInstalledCatalog2752.Placed at 99. These are
file references, independent of the namespace opened in a caller.

Treat genuineAt, orderOfFirstTransfer, eligibleCut, scan_route,
the trial-indexed OnIssued, outputOfIssued, picked_words and the
sourceWith, agreeWith, attachedWith and expandedWith interfaces as
paper obligations here. The table also makes no declaration claim
for installed_seed, GenuineSource.template or PoolTransport.

## Menu and indexed transfer

Use bramcohen/astra-w23-menu at fea73fa26 for partial_eM in
ReaderMenuGrid2752.lean 14, request_eM in ReaderMenuMarginal2752.lean
15, probe_iff and transport in ReaderMenuChoice2752.lean 35 and 70,
and StableAt in ReaderPartialProbe2752.lean 17. EndpointPair, its
move and lift_coordinate remain paper inputs to this review.

Independently checked ReaderIndexedTransfer2752 at a59e80470 on
bramcohen/astra-w21-measure against [PaidTotals2752](PaidTotals2752.md).
For paid_indices, after reversing both sums the two comparisons
with the class totals are in the required directions. The class
type depends on the index, so sum the inequalities over indices
only after the class sum has disappeared. For common_projection
the same nonnegative scale on both sides suffices, including zero.
ReaderLiveFees2752 at 339386afd1 lines 175–185 gives precisely the
three linear combinations after distributing the constants.
The two observation identities can be taken separately from the
arbitrary-test mean of ReaderJointAssembly2752 §3 at 93e7061c0,
fixing both columns and the independent tape before summation.
A table marginal alone cannot distinguish two leaves with equal
table and different history. Keep the class and projection inputs
explicit, including the first missing location and the prior grants.
