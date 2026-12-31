# FinalP and ProductScalar reconciliation

[FoldPlan](FoldPlan2752.md) assigns 1,711,840 B against 5,515,114 B.
The current plan has 1,122 modules in this family, with 1,841,868 B
classified table-heavy. No modules are retired in this report. Raw
additions and planned sizes use different bases until remeasurement.

| Disjoint component | Modules | Planned B |
|---|---:|---:|
| Per-cell step checks | 524 | 1,286,668 |
| Per-cell definitions | 40 | 680,168 |
| Other per-cell files | 54 | 179,493 |
| Scalar files including common definitions | 92 | 594,431 |
| Rank | 157 | 604,204 |
| EBank | 18 | 350,577 |
| FullLow | 9 | 331,027 |
| GBank | 63 | 152,141 |
| Steps | 11 | 287,495 |
| RootCost | 9 | 48,034 |
| Other Product | 23 | 413,081 |
| Other FinalP including FinalPrefix | 122 | 587,795 |

Use the plan count rows of RoleComparison2752. For cells require a
digit after ProductCell, then group by Step, Defs and remainder.
Scalar includes both ProductScalar and Uniform2752FinalPProductScalar.
The 1,220,680 literal span bytes in [Scalar](ProductScalarFold2752.md)
cannot be subtracted from already discounted planning prices.

Even removing the first four rows entirely and adding just 17,824 raw
bytes for the three proof modules at e5a96fab2 leaves 2,792,178 B,
**1,080,338 B over target**. This optimistic calculation would also
remove common definitions needed by the proofs. If Rank, EBank,
FullLow and GBank were all regenerated, the corresponding remainder
would be 1,354,229 B with 357,611 B available to replace all deleted
dependencies and implement the closed checks. These are conditional
scenarios. The three modules alone cannot deliver this saving.

## Coverage and unresolved work

* [Support](ProductSupport2752.md) covers synthetic endpoints and
  injectivity of state ranks. Edge rank coefficients still need their
  own verification. Connect generated offers to these premises.
* [Quota](ProductQuota2752.md) generates exact quota rows and justifies
  early clamping. [Guard](ProductGuard2752.md) shares terminal tests
  at no extra fee. Instantiate the fee leaf checks under the common pin.
* [Stop](ProductStop2752.md) compares supported stopped recurrences
  and gives both entry reads. Supply the physical one-step and
  terminal inequalities, including the first-discard payment.
* [Scalar](ProductScalarFold2752.md) proposes replacing 40 literal
  continuations by accepted pages. Verify the downstream cost of
  reducing generated functions and preserve the full survivor proof.
* [Merge](ProductMerge2752.md) prices the four dominating states.
  The smallest tested global premium is 7,335.096150343 μG in fee
  and 8,132.183451274 μG in mean. None is charged to the ledger.

## Generated bank scenario

At bf284bf7d, the physical entry, guard and item support have a
transcription through [Physical](ProductPhysical2752.md) and
[Items](ProductItems2752.md), pending the kernel. The shared banks use
[leaves](ProductLeaf2752.md), [planes](ProductPlane2752.md) and
[rank scans](ProductRankBank2752.md). No change in the fee assumption.

Charge all twelve new Uniform2752Product modules including the
[segment pilot](ProductSegments2752.md) at raw 64,911 B, plus 39,358 B
for EBankDefs, RankCertDefs and RankSlicesAll. In the old plan replace
all cells (2,146,329), scalar except ScalarV2 (594,431 less 49,160),
EBank (350,577), FullLow (331,027), GBank (152,141), RankCertDefs
(14,020) and RankSlicesAll (4,868). This gives **2,075,150 B**, still
**363,310 B over**. Even that assumes replacement of the per-cell page
and receipt proofs, whose numerical comparisons are outstanding. The
new modules are charged once, including the old first three, and raw
source is only a proxy for the final measured size.

The old RankCertK underscore family costs 243,049 B including 135,269
for fold modules, 24,641 for data and 83,139 for slice assembly. Even
erasing that entire family at zero cost misses the target by 120,261 B.
Erasing also all RootCost (48,034) and the broad StepsR6 through R8
(37,256 + 34,326 + 22,089) would leave only 21,444 B to restore all
these proofs and their shared helpers. This is a sensitivity calculation,
not a proposed removal. In particular the narrow copies use some of
those helpers. The remaining gap requires changes outside the repeated
rank proofs or explicit reallocation across families.
