# Savings and overlap for the low bills

Signs are changes to cost. Time calculations use the assumed two
passes of [LowBillTrades](LowBillTrades2752.md). Decimals show the
arithmetic of the models, with no claim of timing precision. All
rates and the source allowances for new proofs are estimates.
The ledger entry at dd87168cb lists the overruns before changes.

| Group | Direction | Choice | Δ μG | Δ s | Δ B |
|---|---|---|---:|---:|---:|
| G4.1 | spend | D open from six | +0.028091 | −168.117936 | +20000 |
| G4.2 | spend | R broad 6/5 and hot 1 | +0.866222806 | −63243.93168 | +95000 |
| G4.2 | spend | P pool at seven on R | +0.057900567 | −443.34255 outside broad | +25000 |
| G4.2 | spend | RP both together | +0.924123373 | see below | +120000 |
| G5 | spend | B strict binary | +47 allowance | −42.53485 | −15000 |
| G5 | neutral | S remove 23 splits | 0 | −13.65260 | 0 |
| G6.1 | neutral | E predictor, eleven bits | 0 | +12.96620 | −808473 |
| G6.1 | neutral | M nine bits on E | 0 | 0 | −162088 |

See [WalkRankSweep](WalkRankSweep2752.md) for the split prices and
[LowBillMix](LowBillMix2752.md) for the buys and package search.

## Which changes can be combined

**G4.** D and R change different bills. Use the joint criterion in
[WalkPooledSweep](WalkPooledSweep2752.md) for D with RP. It leaves
3.626851648 μG. Charge the increment once. This pool is exclusive
with other panel cutoffs and cannot use independent age, price or
width savings without a joint comparison. WalkCombinedAge is
rejected. No credit for it or its dot grouping.

D removes (438138−154155) · 8 products at 74 μs.
R removes (9946350−186484) · 108 applications at 60 μs.
Both figures require the original dense loops. The residual is

    1313.647408 − 168.117936 + 1208.41632 = 2353.945792 s.

Use unrounded loop costs before taking differences. P changes
the separate fee application count from 78347969 to 34013714
at 10 μs. The parent estimate excludes this fee loop, so including
P adds the **remaining** 340.13714 s to that residual. A model
including fees on both sides would compare 66549.475098 s with
2694.082932 s for D and RP together. Even the latter exceeds
1400 s, before narrow terms, setup and proof overhead. Do not
discount a different optimized implementation by these amounts.

**G5.** Choose at most one of B and S. B assumes a simpler
exclusion proof and one fewer operation at each of 4253485 steps.
It requires a changed handoff and new source comparisons. S removes
1365260 products at the same 10 μs per product. Its case choices
are in [InteriorDropBands](InteriorDropBands2752.md). Recompute
the count after any shared matrix, sparsity or profile reduction.
The split and binary savings have no established disjointness.

**G6.** E requires the original 2088019-byte shared-bank payload.
Subtract 1239546 replacement digits and 40000 reader bytes.
The extra time assumes 324155 entries at 40 μs. M then replaces
1239546 by 1077458 digits, leaving a combined saving of 970561 B
and the same modeled decoder time. See [LateDeltaRates](LateDeltaRates2752.md)
and [LateMantissaTrials](LateMantissaTrials2752.md). The seven-bit
alternative overlaps M and requires a different weighted proof.
If the source manifest lacks the banks, the incremental saving
against that manifest is zero. Reprice the replacement route
including its bank and proof before comparing it to the existing
late source. G6.2 incomplete work is outside the isolated 6000 s
sample and its separate D8 to D16 estimate cannot reduce that
sample. Recheck the common late price for any composition.

The three source estimates use distinct inventory buckets.
Any overlapping removal by a more general trim, decoder or
bundling pass takes priority. Charge surviving files and jobs once
at the final revision. None of these proposals establishes a peak
memory reduction or passes the complete resource test.
