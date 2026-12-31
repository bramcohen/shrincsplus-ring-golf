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
