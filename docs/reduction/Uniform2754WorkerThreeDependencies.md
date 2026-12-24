# Which claims would finish the sampled proof?

**Referee map, 24 December.** This is a paper argument with open inputs for
the 2,752 candidate. References to main use
`ee113a28c82b35999ca111387cd6ee0c3fd856c2`.
As in [Trace](Uniform2754WorkerThreeTrace.md), abbreviate
`Uniform2754Final` by `F/`, `Uniform2754TransportBottomDriver` by
`D/`, its `Outer` prefix by `O/`, and `Alias29Column` by `A/`.
Fix service, opponent and n = Q−2 in [1,2^127].

    Pr(win) ≤ Q·2^−127
       ⇐ L ≤ D(n) and the reference experiment comparison
       ⇐ Trace (10) + (12), including the budget for the actual weights.

L is the original-law mean of the refreshed win probability on
usable keys, with zero elsewhere. It is the same unnormalized mass
called Lwin in [Salt §7](Uniform2754WorkerThreeSalt.md) and
[Paid §6](Uniform2754WorkerThreePaid.md), with the same service,
opponent, horizon and refresh law. Write β = 1+2^−80 and
A = allowanceAt n.
Then D(n) = (Q·2^−127−2^−132)/β − 2^−160.
See [Threshold §1](Uniform2754WorkerThreeThreshold.md) and Trace §7.

| Required input | Reference declarations and work still needed | Price inputs |
|---|---|---|
| Reference experiment | Supply `Uniform2754ImagesKeptCache.Service` and `…Lazy.LocalMatches` (106–112) for every key, context and reachable pick. Bound calls and match the exact optional retry stage. Relate the submitted programs to `…Program.verify` (48–51), signing and keygen. `F/Eager21.experimentBound` (97–101) takes it and uses `F/AllCalls21.allCalls` through `excludedMean`. Specialize at `candidateRun`, `runDomain` and `seed128` as in `F/Run21.fundedRun21` (50–54, 99–100). `F/Fixed21.refreshedMean` (60–69) separately rewrites the placements. | None |
| Original failure law | With `fixedFailures` and `fixedForest` in `F/Fixed21` (79–81), apply `A/KeyLaws.laws` (40–43) to the original law, `lower k = pure k`, and identical failures. Use the resulting seven bounds in `Laws` for `MomentKeyMass.usableMass` and, for tier transfer, `Alias29ExternalRefined.strongRatio`. | None |
| Sampled law and tiers | Construct Trace (5)–(7) with the full mask, counting law inside each class, independent starts, digest and tape. `O/MeterDispatch.exact_mask` (48–53) identifies the sets using the predicate equality `O/MeterStamp.seen_same`. Prove Trace (4) or bound the new weak mass. | None |
| Installed cover, Trace (12) | Prove L ≤ 𝔼 X + b₀ and 𝔼 X ≤ 𝔼(ℓ+H₊+I) + b₁ by actual replay, including verifier reads, first differences, agreeing wins, Late, retry and any residual. For `loss` and `premium` the reference comparison is `O/ServiceSignal.inclusive` (47–49) under `SignalEvents` and `Coupled` (`O/ServiceCopied`, 35). Use one union. | None |
| Local charges and meter | Apply `O/ServicePrice.charge` (69–71) on entire classes. Prove (8) on hidden partitions and (9) on list prefixes, including disjoint groups. `O/MeterIssue.wired` and `O/MeterPayable.capped` support `O/MeterEvaluation.eval_at` (42–49). `O/MeterStamp.tagged` transports alarms at permitted lengths. `O/MeterFlow.in_time` feeds `O/MeterEngine.posted_total`. Trace §5 uses timing directly, `D/LivePath.path`, `path_hash`, `path_other` and `path_sign` (23, 29, 46, 56) for the paths, `D/LiveMove.digest_move` for framed hash and signing in the new induction, and `D/Lists.averaged` for fixed lists. The ordinary step is proved in Trace. | None |
| Quote bound in (10) | Use the ten-load calculation below, with the relaxed secondary test when needed, or `Physical.fit`. `F/Schedule.strongSchedule` and `weakSchedule` at zero retry exponent bound the preselected quotes by A and 3A respectively. | `high`, `four`, `three`, `other` and caps |

**Which receipts survive?** See the [field map in Trace §1](Uniform2754WorkerThreeTrace.md#what-replaces-replay-receipts).
Keep the actual key, oracle and retained event in the comparison,
the correct joint law and the replay and timing obligations.
`F/Receipts21.Evidence` (47–64) factors those data via `hs, ho, hk`.
The direct route uses (12) in place of `paid`. It bypasses the
specific pins, per-key executions, slot types, classification and
`O/PhysicalReceipts.Receipts` (33–41) and its `transport` theorem (from 42).

**Which price theorem is used?** The direct D route bypasses `fundedRun21`,
`fundedGuide21` and `fundedResampled21` with their 5,765.18678
pool (caps 2731 and 4980), and `F/Forest.forestBound` with its route-specific pool.
For Trace (10), comparing the bodies of `D/Lists.posted` (45–46) and
`F/Schedule.quote` (26–28) identifies the former with `ofReal` of the
fixed quote. This reading takes `charge` in `Stopped.Reader` to be
`Stopped.charge` (`A/Stopped`, 26), explicitly qualified in `quote`. `A/Stopped.permitted` follows from the strong schedule or weak
length 2^40. `A/Stopped.posted_le` (35–37) gives infimum ≤ fixed.
Trace uses the fixed quote directly.

## The four price inputs

Use the proof of the price step in the [ten-load series](https://github.com/bramcohen/shrincsplus-ring-golf/tree/41f79ac4464155321c5a6dbed65ff9dc7b535cd0/src).
Take the hypotheses in `F/Run21ActualTen` 63–67. Each bill times 10^6
must fit its own µG budget. The figures below are **proposed upper
bounds**. They include the more expensive of the two warm estimates.

| Input | Bill | Budget in µG |
|---|---|---:|
| `high` | `largeBill (during deepRate)`, see [Deep §2](Uniform2754WorkerThreeDeep.md) | d1 = 1012.982 |
| `four` | `tableCost actualFour` | 958.920 + 117.578906 + 0.123 |
| `three` | `Triple.actualThree` | 1870.230649 |
| `other` | `Triple.totalResidual` | 376.549258 + 508.13 + 1199570944/2^20 + 9.199 |

Take fourPrice = warm + terminal and
lo = fourPrice + threePrice + residualPrice + 0.123.
The fee is in the first inequality on the retained bill and appears
once in lo. `F/Loads21.retained_exact` (13–14) identifies
`tableCost actualFour` with the sum of all 26 `retainedAt` terms
divided by 10^6. The [warm branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofWarmTail.lean#L85-L89)
gives the required shape of bound at 958.920 if `dutyPrice E` fits
the terminal budget. `WarmTail.close` itself takes `Funded 9` at the
stated price, `Current`, `Due guide E` and the nineteen `Tight.Witness`
terms.

**The hypothesis `Current` is false at that revision.** In
[`ChainRimWarmIdle`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmIdle.lean#L23-L25)
take v = `.released 6 1 1 false`, u = 16 and flag = true.
By [`pairRate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L19)
the two empty tickets use `Flex.basicWeight`. A released status
is not live, so [the assignment](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinFlexOrdinary.lean#L13-L14)
at M = 1 pays [`density`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinEndSimple.lean#L13).
Here 4·6+1+1 = 26, so 26+11 > 36.
[`endUnits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinEndRate.lean#L11-L14)
gives 8 and the left side is 8/2048.
[`Warm.units`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmCore.lean#L14-L19)
gives 4 since 6 ≤ 7 and the radius is 1. Thus
[`Warm.basicWeight`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmCore.lean#L58-L60)
on the right is 4/2048. Even the local age checks at 36 hold,
since 26+9 ≤ 36. The comparison fails for every u in this example.
The 958.920 entry is a budget assumption. Establishing that price
requires a different argument or a corrected interface and proof.
The [warm note](Uniform2754WorkerThreeWarm.md) gives the physical
argument for the corrected rate and identifies two public patches.
It also explains why the installed idle-owner quote fails.

In the series, `F/Board21Actual.combinedLedgerActual` (12–22) and the
two rewrites in `F/Run21ActualTen` (78–84) give the ordinary bound.
With `PairedLow.verified` and `high` this is
`ClosedHigh.Screened lo d1`. In the posted version `F/Run21Ten`
(60–67,76–83), `F/Board21.combinedLedger` uses `PhysicalSum.Ledger C`
and `tableCost (PhysicalSum.posted C 26)` instead. The price argument
here needs only the actual sum. The series also gives `tripleRows_actual`
in `Uniform2754LightTriplePrice` (25) and `residual_le` in
`Uniform2754LightResidualBridge` (18–24) for the other two row sums.

## Why the low price can exceed 4,980

The original signatures of `ClosedHigh.screenedFits`, `ClosedHigh.replayFits`
and `F/Run21ActualTen` at the series revision above require lo ≤ 4980. At warm = 951.624
the table would give lo = 4977.434813. That warm figure is a forecast.
At warm = 958.920 the table gives **lo = 4984.730813**. Hence a direct
application of those signatures fails.

There is a shorter sufficient argument on paper. In the next paragraph
all source names have prefix `Uniform2754`. We use the three fields of
`ClosedHigh.Screened` (`Remaining`, 16) and `ClosedHigh.screenedFits`
(34). `Ledger2754.Screened` (`RaisedLedger`, 13) adds the field
`high`, and `Ledger2754.screenedFits` (32) takes that stronger input.
Given `ClosedHigh.Screened lo d1`,
`Remaining.screenedPrices` (21–32) in namespace `ClosedHigh` gives

    Prices 2787 (151/138 · lo) (151/138 · d1) 109.

Apply `Ledger.flexible` (51–64) with a = 277, b = 151/138 · lo − 3089,
c = 151/138 · d1 − 1136 and e = 23. Its two limits become

    277 + 151/138 · lo − 3089 ≤ 332225862 / 10^5,
    151/138 · d1 − 1136 + 23 ≤ 1876999989999 / 10^9.

The first holds up to **lo = 21163192239/3775000**, between 5606
and 5607. Thus lo ≤ 5000 is sufficient, leaving
2288192239/3450000 on the first inequality at 5000. The second follows
from d1 ≤ 2731. This gives exactly the `Fits` conclusion of
`Remaining.screenedFits` (34–42). In `ReplayLedger.replayFits` (9–24)
substitute this proof for `old` on line 17. Only `old.2` is used.
The first component follows from `screenedPrices` and the replay and
tail prices with no secondary limit. This proves the same conclusion
under the lo ≤ 5000 hypothesis.

The wider argument appears in
[`screenedFitsWide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/214c10020dbbe474a374de2d7fe7ff48e4399ee9/src/Uniform2754ScreenedWide.lean#L12)
and [`replayFitsWide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/214c10020dbbe474a374de2d7fe7ff48e4399ee9/src/Uniform2754ReplayWide.lean#L12).
The [actual-side caller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/cf3eec4693519b60ed6456d29434e6b80c23a601/src/Uniform2754FinalRun21ActualTen.lean#L69-L86)
takes the wider limit and passes it to the latter lemma. This
identifies the declarations used by the paper calculation.
An integrated build of the calling chain is a separate check.

Use `Policy.route23` and `Policy.tenPrice.1` (series `ReplayVerified23`
29–30 and `ReplayTen` 20–23). As in `F/Global21Ten` (83,90–91), supply
the resulting `Fits room` and nonnegativity of room + gain to both
schedule lemmas. Indeed,

    room + gain = 19453.84271 − 12816.44148 − 151/138 · (lo + d1).

Thus lo + d1 ≤ 45798068487/7550000 suffices. The table gives
**5997.712813**, leaving **10306734977/151000000 > 68.256523**.

**This calculation needs the ten-load direct price from the series.**
Using main’s `Policy.sevenPrice.1` (`ReplaySeven`, 37–40) instead gives

    (19453.84271 − 13145.55862) · 138/151 = 43527160221/7550000.

This pool falls short by **35111430343/151000000 ≈ 232.526029**
in units of lo + d1. Even the smaller warm estimate falls short by
34009734343/151000000 ≈ 225.230029. These are deficits for the stated
upper bounds. Check both direct prices, the two warm cases and each
secondary inequality with
[the exact arithmetic](scripts/Uniform2754WorkerThreeDependencies.py).
All four input estimates still require proof on one assignment.

## Alternative via the physical invoice

On main use `Uniform2754ChainPhysicalInvoiceBudget` (22–33,44–45),
`…Batched` (9–21) and `…Fit` (11–26). On one `exactRows` vector
`Prices` has six fields. `Physical.Inputs` has five bounds on
three, complete, gap, late and the 26 retained charges, the last
against warm + terminal + 0.123. `Prices.total` combines the six
fields with 0.123 and 9.199. Use a price vector with the intended
warm field. The `batchedTargets` on the cited main takes 951.624.

With `high` at hi ≤ 2732.58277 and p.total + hi ≤ 6237.8397285,
`Physical.fit` uses `physicalLow` and `Small.Panel.allPagesFit`
to return `⟨room, fit, ok⟩`. Pass fit and ok to the same schedule
lemmas as in `F/FixedLoss` 98–99. This route can use the retained
bound directly. It does not derive the posted `four` bound from it.

**Final check.** With total sampled mass ≤ 1 and
b₀+b₁ ≤ n·`F/Outer.perAction`, mWeak ≤ 33.252044 ppm suffices.
Tier-preserving subassignments inherit < 0.024063 ppm. See
Trace §§2,7 and its [exact script](scripts/Uniform2754WorkerThreeTrace.py).
The direct bridge uses no `Refined.blend`. The alternative
`F/FixedLoss.mixed_horizon_fixed` (29–52) calls it at line 44 and requires
the keywise pay bounds and bridge of Trace §7. Neither route
supplies `F/Messages21` receipts, size, cost or boundary horizons.
