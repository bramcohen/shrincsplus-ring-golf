# Keep reached receipt comparison independent of the selector

On 294619a82 in ReturnRelation, inside the section of Receipt.At.shared,
retain through Receipt.Shared.sameBytes and use the following boundary.

```lean
theorem Receipt.At.sameOutput (a : l.At s w m q z) (b : r.At s v n q y)
    (fields : l.Shared r → l.Fields r) : z = y :=
  let common := a.shared b
  common.sameBytes (fields common) a.bytes b.bytes
```

This uses only the two actually produced receipts at the same key
and the component comparison for this pair. No global salt selection
or transfer to an arbitrary first trial is necessary. In particular
the two messages can differ. The caller must produce At from the
actual terminal, and discharge fields using those same two records.
This is the direct target of [ShellNonce](ShellNonce2752.md).

## Cut the imports at the consumers

Keep all declarations available. Preserve the order of proofs in each
block and reinstate local variable binders where a section is split.

* PoolScope through memberRaw needs GrantMessages, VectorSource,
  ReaderPhysicalControlReplay2752 and SignLogInstalledGridColumn2752.
  Move BaseRules through roomOfColumn to PoolFields importing PoolScope
  and GrantCount. Make PoolCount and PoolComplete forward to PoolFields.
* TopStep imports PoolScope. Retain through scanInput. Remove the
  BaseRules binder in that section. Move scanRows through scannedPopulation
  with the original binders to TopPopulation importing TopStep and
  PoolComplete. Forward TopInstalled there if required by old clients.
* ReturnChoice imports TopStep. ReturnRelation imports ReturnPack and
  ReaderPhysicalSuccess2752. Preserve Source.Fits, fitted, winnerOf,
  receiptOf, the field comparisons and the direct theorem. Move the two
  SignedRow blocks before the receipt and the tail from HeadAgreement
  through selectedOfShots to ReturnPrior importing ReturnRelation,
  TopPopulation, ReaderPhysicalTrial2752 and SignLogTargetTape2752.
  Point ReturnPopulation, ReturnBytes, ReturnSingle, ReturnTransfer,
  ReturnShot and ReturnSupplier to ReturnPrior. Keep additional imports
  on the direct side where a retained proof needs them.
* Allowance imports ReturnRelation. ReaderInputs still imports Allowance.
  ReaderPopulation imports both ReaderInputs and ReturnSupplier. Check
  ReaderInputs for the direct route and ReaderPopulation for compatibility.
  Preserve the old selector proof only on the latter.

In the RoleComparison graph after MaskCore, hold the 200 roots and
retain RunPopulation, Counted, InactiveCount, GrantMessages, VectorSource,
ColumnMenu, PreColumn, GateRanks, ReturnFields, PoolRaw, ReaderInputs,
TopInstalled's direct prefix, Offered, GrantHide and the control replay.
The original analogues of the moved modules account for 52579 planned
bytes including ReaderPhysicalTrial (3005). Do not credit that file if
separately required. GrantCount, GrantSource and VectorCount alone
account for 12581. The first 31 folded files were 110036 planned and
78760 raw including all forwarders. Replace the 110036 once using the
new direct closure. The 52579 overlaps that comparison. Include the
new bridge and all direct imports. Credit no μG or CPU.
