# Trade evidence for the low bills and shared arithmetic

These rows supplement the source and time IDs of StepCensus2752
at b06df653e. Each identifies a paper option, with its own stage
and owner. The allocation rows retain their existing owner and
stage. Every option below has a written argument, no final timing
measurement and no claim of authorization. Measurement rows
remain at stage 2 until the final run. The table records changes
to costs. Negative values are savings. **Do not total the rows.**

The evidence names and commits are on bramcohen/astra-w17-census.
For the 60-lane suffix estimate also use AreaMix2752 at 37d1a1ae0
on bramcohen/astra-w23-census. SS means SourceStructure2752 at
f5ee41038, S8 refers to the early grid encoding in SizeTrades2752
at 274ff40cd. For R and P the product and source allowances are
from LowBillROI2752 at d4db32c43.

| Source ID | Time ID | Option | Stage | Owner | Evidence | Δ μG | Δ B | Δ s |
|---|---|---|---:|---|---|---:|---:|---:|
| 10.7.4 | 11.5.4 | F before weakening | 3 | astra-w17 | [LowBillMix](LowBillMix2752.md) `d4db32c43` | −4.579066021 | 4096 | 2 |
| 10.7.4.1 | 11.5.4.1 | D open prefix | 3 | astra-w17 | [LowBillROI](LowBillROI2752.md) `d4db32c43` | +0.028091 | 20000 | -168.117936 |
| 10.7.4.1 | 11.5.4.1 | D except fine q17 | 3 | astra-w17 | [DirectFineFront](DirectFineFront2752.md) `3f228eb68` | −0.014966 | 24096 | -160.973532 |
| 10.7.4.1 | 11.5.4.1 | D except 14 and 19–26 fine | 3 | astra-w17 | [DirectFineSweep](DirectFineSweep2752.md) `9f16d62fa` | −1.000898 | 24096 | -2.464792 |
| 10.7.4.1 | 11.5.4.1 | All fine | 3 | astra-w17 | [DirectFineSweep](DirectFineSweep2752.md) `9f16d62fa` | −1.404249 | 4096 | 112.508564 |
| 10.7.4.1 | 11.5.4.1 | Share rear, installed threshold | 3 | astra-w17 | [DirectRearShare](DirectRearShare2752.md) `26816045e` | 0 | 22000 | -427.659394 |
| 10.7.4.1 | 11.5.4.1 | Carry proof for rear sharing | 3 | astra-w17 | [DirectRearCarry](DirectRearCarry2752.md) `065332583` | 0 | 0 | 0 |
| 10.7.4.1 | 11.5.4.1 | 14 and 19–26 fine, D elsewhere, shared | 3 | astra-w17 | [DirectFineSweep](DirectFineSweep2752.md) `9f16d62fa` | −1.000898 | 46096 | -464.883688 |
| 10.7.4.2 | 11.5.4.2 | R alone | 3 | astra-w17 | [WalkRankSweep](WalkRankSweep2752.md) `222a31f13` | +0.866222806 | 95000 | -63243.93168 |
| 10.7.4.2 | 11.5.4.2 | P on R, fee loop only | 3 | astra-w17 | [WalkRankSweep](WalkRankSweep2752.md) `222a31f13` | +0.057900567 | 25000 | -443.34255 |
| 10.7.5 | 11.5.5 | T strict ceiling | 3 | astra-w17 | [LowBillMix](LowBillMix2752.md) `d4db32c43` | −6285115/1048576 | 4096 | 2 |
| 10.7.5 | 11.5.5 | S1 remove 27 splits | 3 | astra-w17 | [LowBillMix](LowBillMix2752.md) `d4db32c43` | +1008500/1048576 | 4096 | -13.33428 |
| 10.7.5 | 11.5.5 | S remove 23 splits | 3 | astra-w17 | [LowBillROI](LowBillROI2752.md) `d4db32c43` | 0 | 0 | -13.6526 |
| 10.7.5 | 11.5.5 | B binary allowance | 3 | astra-w17 | [LowBillROI](LowBillROI2752.md) `d4db32c43` | +47 | -15000 | -42.53485 |
| 10.7.5 | 11.5.5 | InteriorPacked after SS9 | 3 | astra-w17 | [InteriorPackedFold](InteriorPackedFold2752.md) `fb563383e` | 0 | -93084 | 5 |
| 10.7.6.1 | 11.5.6.1 | E on original banks only | 3 | astra-w17 | [LowBillROI](LowBillROI2752.md) `d4db32c43` | 0 | -808473 | 12.9662 |
| 10.7.6.1 | 11.5.6.1 | M on E | 3 | astra-w17 | [LowBillROI](LowBillROI2752.md) `d4db32c43` | 0 | -162088 | 0 |
| 10.7.6.2 | 11.5.6.2 | 56 regular lanes D16 vs D8 | 3 | astra-w17 | [AreaSweepSuffix](AreaSweepSuffix2752.md) `ad45702b1` | +27.15 | 0 | -3996.47 |
| 10.7.6.2 | 11.5.6.2 | Mixed 60 align and skip vs regular mixed | 3 | astra-w17 | [AreaSweepSuffix](AreaSweepSuffix2752.md) `ad45702b1` | 0 | 24000 | -1422.214 |
| 10.7.6.2 | 11.5.6.2 | Variable widths 150 after alignment | 3 | astra-w17 | [AreaVariableWidth](AreaVariableWidth2752.md) `8501e6379` | 0 | 12000 | -860.697 |
| 10.7.6.2 | 11.5.6.2 | Variable widths 300 after alignment | 3 | astra-w17 | [AreaVariableWidth](AreaVariableWidth2752.md) `8501e6379` | 0 | 12000 | -73.392 |
| 10.7.6.2 | 11.5.6.2 | Equal runs on Variable 150 | 3 | astra-w17 | [AreaUnitRuns](AreaUnitRuns2752.md) `3ad409e59` | 0 | 14000 | -349.977 |
| 10.7.9.3 | 11.5.9.3 | Exact78 after SS4 | 3 | astra-w17 | [RimSupport](RimSupport2752.md) `0a584f5b2` | 0 | -154230 | 0 |
| 10.7.9.3 | 11.5.9.3 | Fresh28 after SS4 | 3 | astra-w17 | [RimSharedGrid](RimSharedGrid2752.md) `c228d1101` | 0 | -114101 | 0 |
| 10.7.9.3 | 11.5.9.3 | Early34 scale alone vs S8 | 3 | astra-w17 | [RimSharedGrid](RimSharedGrid2752.md) `c228d1101` | 0 | -199263 | 1 |
| 10.7.9.3 | 11.5.9.3 | Adaptive jobs after SS12 pro rata | 3 | astra-w17 | [RimRouteFold](RimRouteFold2752.md) `20d0e7601` | 0 | -331530 | 20 |
| 10.7.9.3 | 11.5.9.3 | Trim blocks after SS2 | 3 | astra-w17 | [RimTrimFold](RimTrimFold2752.md) `980760c06` | 0 | -222847 | 15 |
| 10.7.9.3 | 11.5.9.3 | Trim rows | 3 | astra-w17 | [RimTrimRow](RimTrimRow2752.md) `c33a216dd` | 0 | -238158 | 0 |
| 10.7.9.3 | 11.5.9.3 | Unused expected after SS2 | 3 | astra-w17 | [RimUnusedExpected](RimUnusedExpected2752.md) `a93f585b4` | 0 | -114345 | 0 |
| 10.7.9.3 | 11.5.9.3 | Share Stripe for both books | 3 | astra-w17 | [RimRankShare](RimRankShare2752.md) `77cf0efc4` | 0 | -140562 | 30 |
| 10.7.9.3 | 11.5.9.3 | Share Stripe constructors | 3 | astra-w17 | [RimRankShare](RimRankShare2752.md) `77cf0efc4` | 0 | -78890 | 0 |
| 10.7.9.3 | 11.5.9.3 | Batch after both Stripe changes | 3 | astra-w17 | [RimRankBatch](RimRankBatch2752.md) `b8f2624b2` | 0 | -41043 | 5 |
| 10.7.9.3 | 11.5.9.3 | Stored radius vs S8 | 3 | astra-w17 | [RimGridRadius](RimGridRadius2752.md) `9b0af9492` | 0 | -316458 | 1 |
| 10.7.9.3 | 11.5.9.3 | Regenerate radius after SS2 | 3 | astra-w17 | [RimGridRadius](RimGridRadius2752.md) `9b0af9492` | 0 | -360917 | 1000 |
| 10.7.9.4 | 11.5.9.4 | Buckets after full SS18 | 3 | astra-w17 | [RimBucketShare](RimBucketShare2752.md) `5a3ef33a6` | 0 | -60006 | 0 |
| 10.7.9.4 | 11.5.9.4 | Openings outside BinsU | 3 | astra-w17 | [AreaScopeShare](AreaScopeShare2752.md) `872e2fab0` | 0 | -13732 | 0 |
| 10.7.9.7 | 11.5.9.7 | Overlap units after SS9 | 3 | astra-w17 | [OverlapCostFold](OverlapCostFold2752.md) `11af4a4b2` | 0 | -40918 | 16 |
| 10.7.9.7 | 11.5.9.7 | Edge table after SS9 | 3 | astra-w17 | [EdgeBlockFold](EdgeBlockFold2752.md) `70a505627` | 0 | -35763 | 2 |
| 10.7.9.7 | 11.5.9.7 | Outside openings after SS9 | 3 | astra-w17 | [AreaScopeShare](AreaScopeShare2752.md) `872e2fab0` | 0 | -4548 | 0 |
| 10.7.9.7 | 11.5.9.7 | Six outside tables after SS9 | 3 | astra-w17 | [OutsideSuffix](OutsideSuffix2752.md) `519321907` | 0 | -33028 | 25 |

## Compatibility

* Direct D, the fine alternatives and the combined shared
  schedule replace one another. The two direct product counts
  are sensitivities for a factored implementation. Keep the
  original numerical comparison until a separate clipping and
  rounding allowance is certified. The all-fine time uses
  1520386 additional products at 74 μs. F can weaken the
  retained total less, once. Leave the correction outside F.
* The interior pricing alternatives T, S1, S and B are exclusive.
  The binary allowance is provisional. The bank changes E and M
  require the original banks and give no credit on an inventory
  without those banks.
* For regular D16 retain the separate 56-lane price. For mixed
  60 use the mixed schedule price instead. Alignment and skipping
  change time at fixed mixed price. At most one variable-width
  option applies. Equal runs at 150 has a slower sensitivity
  of +198.104 s in the same paper.
* The early grid has three alternatives. Neither stored choice
  adds to SS2. The unused expected lists are a separate removal.
  The rank batches are incremental after the two rank changes.
  Use the four-record fallback instead of eight if necessary.
  For adaptive jobs this table uses the file-only SS12 debit.
  A ledger replacing the full row must use its larger debit.
* Reprice opening commands at the final order. Keep all scope,
  comparison, heartbeat and memory qualifications of the cited
  notes. No source model, estimate or digest certifies a build.
