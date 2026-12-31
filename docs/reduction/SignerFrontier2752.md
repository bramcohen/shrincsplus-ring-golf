# Two signer import changes on the combined graph

This is the two-client portion of SignerBypass2752 at 090ff7f46
after the indexed insertion at 8c645b4c8. There is no second saving
for PairWide. The statements of selectPhys_some, tail_unlocked,
upper_locked, tip_packet and pair_packet remain literally unchanged.
This proposal changes only imports.

For each client x remove its edge to y. In the planned graph used by
[LeafValues2752](LeafValues2752.md) start a set Z at y and add a
dependency of Z only when every surviving user of the dependency
lies in Z and it is not a root. Stop at the boundary of the proposed
signer removals. Take the union of the imports of Z outside Z and
remove everything reachable by another import of x. Among the
remaining names keep just those not reachable from another one.
Insert these names in place of y. Every path from x via y to a
survivor first leaves Z at a boundary name and can thus be replaced.
Conversely every inserted dependency was already reachable, and
none can lead back to Z by the user test and acyclicity.

* SignGiveUpCover2752 replaces Uniform2752FreshFromQuotes by
  PaidRetry2752, Uniform2752FreshVisitAvg2 and Uniform2752PaidBridge.
  This removes 14 modules worth 33,256 reduction and 33,119 program
  bytes. Keep PaidRetry2752 and PaidAbsolutePrices because of the
  additional moment consumer. Check instance search and simplification
  after omitting the Checks instance and history_start.
* Top2752ScanPackets replaces HT3RouteMarksTip by Alias29TreeDouble,
  HT3Coeff2752, HT3LaunchMatched2752, HT3LaunchRetry2752,
  HT3RootScan2752 and SignPathPads. This removes eight modules worth
  17,613 tree and 4,830 program bytes. In particular the memory address
  LeafMark.triples is the definition in LeafMarkExit. It is distinct
  from the removed theorem LeafValues.triples. The triple predicate
  remains in HT3MarksExport.

Both closure differences are disjoint. The 88,818 B subtotal precedes
the import charge. Require the full client builds and a fresh closure
check after integration. This graph calculation says nothing about
other branches adding clients or about inferred instance use.

## Replay

Run `python3 -I -B docs/reduction/scripts/SignerFrontier2752.py DIR REPORT`
with the same count inventory and module report as LeafValues2752.
The nine output lines have SHA256
`7b0936b8376f27435268f56a7a2e4ddbccba3e1946adfc9b43cc5c79218c34f2`.
The two import changes at 21c252e51 cost 49 and 118 B respectively.
The conditional reduction after both charges is 88,651 B.
