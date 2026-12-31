# Full route after the nine fold trials

**The current conditional route is 40,877,123 B, or 7,322,691 B over
32 MiB.** Meeting every original [FoldPlan](FoldPlan2752.md) target
would still leave 6,164,407 B to save. Holding the first four estimates
and achieving the remaining five targets leaves 5,864,309 B. Even
matching the accepted reduction shell would then leave 1,873,813 B.

The first four lines reconcile the input to the allocation. Sum only
the rows between the allocation line and the total. All sizes are B.
Int3 is the only measured source change in the reconciliation. No
column measures a linked submission.

| Scope | Before folds | Conditional now | Original target | Basis |
|---|---:|---:|---:|---|
| [Full scope](FullScope2752.md) | 74,664,543 | | | Forecast including unwritten proofs |
| Int3 changes, raw old → new | 209,552 → 3,243,830 | 0 extra credit | 0 extra credit | Measured, outside sum |
| [Data cuts](SizeRoutes2752.md) | −13,554,137 | included | included | Conditional |
| [Replay cuts](ResidualMix2752.md) | −2,955,022 | included | included | Conditional after overlap reserves |
| **Allocation after cuts** | **58,155,384** | | | Starting ledger |
| 1 [Front and selection](FrontStatus2752.md) | 6,845,476 | 963,836 | 1,134,493 | Projection before integration overhead |
| 2 [Chain](ChainStatus2752.md) | 5,436,413 | 1,475,156 | 1,475,156 | Design allowance only |
| 3 [FinalP and ProductScalar](ProductGroups2752.md) | 5,515,114 | 2,031,433 | 1,711,840 | Projection with rank replacements |
| 4 [Retained arithmetic, donor and rank](RetainedSupply2752.md) | 3,637,490 | 845,345 | 1,294,379 | Generated source and helpers measured, substitution conditional |
| 5 InteriorBand and InteriorFold | 1,583,554 | 814,956 | 666,321 | Pool and scaled adapter, conditional |
| 6 LargeFirst and HighSource | 1,874,430 | 1,787,433 | 1,017,303 | Book proposals and helper reserve |
| 7 OrdinaryHistory and OutsideTriple | 1,613,817 | 1,594,147 | 952,501 | Edge replacement and history helper |
| 8 IncompleteD and LatePrefix | 848,793 | 591,654 | 597,820 | Packed ranks and two helpers |
| 9 Cached execution and PairedLow/High | 695,072 | 394,967 | 490,830 | Cache proposals, paired costs held |
| Other few-time proofs | 6,562,741 | 6,562,741 | 6,562,741 | Held including 1,367,676 unwritten |
| Shared fold proofs | 0 | 272,971 | 272,971 | New allowance counted once |
| Tree and search | 3,955,236 | 3,955,236 | 3,955,236 | Held |
| Programs | 11,176,301 | 11,176,301 | 11,176,301 | Held |
| Reduction shell | 7,299,387 | 7,299,387 | 7,299,387 | Held including 1,246,076 unwritten |
| Support | 950,431 | 950,431 | 950,431 | Held |
| Assembly | 161,129 | 161,129 | 161,129 | Includes allowances |
| **Full route** | **58,155,384** | **40,877,123** | **39,718,839** | Conditional |
| **Above 33,554,432** | **24,600,952** | **7,322,691** | **6,164,407** | Conditional |

## Conditional changes since the first four designs

These replace only the allocated residuals. Raw replacement sizes include
proof code. No extra reduction for minification, shell trials, or shared
helper reuse. No μG or build-time credit.

* 5. [Dictionary](InteriorDictionary2752.md) c1bcd2d81 and pool helpers
  save 715,866 B conditional on replacing the full tick route. Add
  3,499 for [scaling](InteriorScaled2752.md) a2f2e5a3b and replace
  98,669 by 42,438 for the first 25 books. The missing pool certificates
  and remaining integration are unpriced.
* 6. [FirstBook](FirstBook2752.md) replaces 138,888 by 45,527.
  Charge 4,096 once as a provisional decoder allowance across stages
  5 and 6, plus 2,268 for [carrier inversion](CarrierInverse2752.md)
  7f08d4bf5. No savings assumed for the inverse itself.
* 7. Replace 28,238 by 5,172 for [backward edges](OutsideBackward2752.md)
  25db2a550 and charge 3,396 for the history helper 9a90e5fb3.
* 8. Replace 401,259 by 140,513 for [rank suppliers](IncompletePacked2752.md)
  96a650fc4 and charge 2,652 and 955 for 434ccedfe and a9d7c0ed6.
  Count only one late budget proof.
* 9. [Cache batches](CacheBatch2752.md) 4154bdc79 replace 513,729 by
  213,624. Keep 181,343 paired bytes. The 396 independent integer
  matches check the proposal calculation. Kernel results remain separate.

## Scope

Int3 at b45a02cdd changes 760 Lean sources relative to 1c37db3f2,
674 added and 86 modified. The raw increase is 3,034,278 B. These
ports implement supplier changes already assumed by [the private
graph](PrivateReach2752.md). Only a fresh reachable closure can price
their incremental contribution. No separate cut for old profile
literals, Fusion, selection witnesses, minification or pruning is added.
Holding Chain instead of assuming its design allowance raises the
current gap to 11,283,948 B. Spending the unused Front allowance would
add another 170,657 B. Compare [roles](RoleComparison2752.md) on the
same basis before replacing the shell figure.

Run `python3 -I -B docs/reduction/scripts/FullRoute2752.py`. The 19
lines have SHA256
`cb9a914b620d593c5b2b2c3639aadd697d4902af6556dcdd7fde8f1715649a95`.
With both Git trees present, append `--recount` for the Int3 raw counts.
