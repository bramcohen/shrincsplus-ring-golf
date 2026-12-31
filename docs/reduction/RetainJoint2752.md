# Direct joint retain at 2,752

## Main statement

At `70b4f85394` put W = PackedRow.MenuDP.sharedRaw.expand,
Z = (fun _ q d => Temperature.joint W q d) and H = 2^500.
Use the following numerical bounds in µG.

| Input | Upper |
|---|---:|
| Adjusted.directPrice H Z | 918.182972 |
| dutyPrice (Radius.naturalDeck gridUnit) | 105.096406426 |
| F before fee | 1023.279378426 |
| Sum of retainedAt including fee | 1023.402378426 |

Take **F = 1023.28**. This is inside the original 1064.02 allowance.
The proof uses the localFour comparison at Z itself. No
Temperature.Current, offset difference, or Tight.Witness is required.
The pricing inputs are numerical paper results with the assumptions
below. The physical implication already has source declarations.
There is no new kernel certificate here.

## Physical implication

Use the namespace and opens of the last section of
[Uniform2752LocalFourM1](../../src/Uniform2752LocalFourM1.lean).
Here is the specialization inside Adjusted.Tight.Bulk.

```lean
theorem retain_joint2752
    (direct : directPrice (2^500)
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)
      ≤ 918182972/10^6)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 105096406426/10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ 102328/100 + 123/1000 := by
  exact (retain_natural (by positivity : 0 < (2 : ℕ)^500) direct terminal).trans
    (by norm_num)
```

1. In [LocalFourJoint](../../src/Uniform2752LocalFourJoint.lean),
   PhysicalSum.ChainRim.Temperature.jointValid1 W sharedReady feeds
   Cohorts.Offset.fourCheck_of_guide1 in Temperature.fourCheck_joint.
   The Ready proof is PackedRow.MenuDP.sharedReady from
   [WarmMasks](../../src/Uniform2754ChainRimWarmMasks.lean).
   This supplies Adjusted.FourDirect guide (fun _ => Z).
2. In [LocalFourNatural](../../src/Uniform2752LocalFourNatural.lean),
   Bulk.posted_le_adjusted_four uses Offset.directPriceFour for j < 3
   and localFour_bill_le followed by lossBill and splitLoss otherwise.
   Bulk.four_at_natural_four applies it with Radius.naturalChecked
   at gridUnit and uses Adjusted.combinedPrice. Its conclusion for
   tableCost (posted (localFour guide) 26) is at most the sum of
   the two prices divided by 10⁶, with no fee yet.
3. Bulk.four_total_at_four applies the numerical bounds.
   Bulk.actualFour_total uses [PhysicalSum.localFour26](../../src/Uniform2752LocalFourLedger.lean)
   to include 123/1000 exactly once before division by 10⁶.
4. Bulk.retain_natural in LocalFourM1 rewrites tableCost actualFour
   using [Ordinary2754.retained_exact](../../src/Uniform2754FinalLoads21.lean)
   and cancels the positive denominator. Bulk.m1_natural_walk also
   accepts these D,T caps since D ≤ 958.914184783. Its interior and
   late hypotheses remain separate.

## Checking the joint price

Use only the first price column of the directed replay in
[RetainDelta](RetainDelta2752.md). In particular the warm scan in
that calculation uses the actual joint word positions at the same
states as the offset scan. It evaluates Z directly. Keep the
shared menu identifications, rank books, positive moment checks
and strict floating point model of that note. There is no signed
subtraction in this bound.

For the exact load obligations let R be the rate in
[Adjusted.directPrice](../../src/Uniform2754ChainRimWarmSweep.lean),

    R = accountRate (lanes shelf H) (finalLane HistU16B8N1.catalogue H) Z.

For t : Fin 28 prove

    10⁶ · Σ k : Fin 3, Load.commonPrice k t · R k t ≤ Zcap[t.val] / 10⁹.

Here Zcap is the integer tuple Z in the
[checker](scripts/RetainJoint2752.py). The first two entries vanish
by [accountRate](../../src/Uniform2754ChainRimOffsetAction.lean).
Exchange finite sums in [tableCost](../../src/Alias29ContactsBill.lean)
and distribute 10⁶. The 26 separate ceilings sum to 918182971307
billionths, below 918182972000. They can be relaxed jointly by
693 billionths. The upper endpoints themselves sum exactly to

    2167998244393443554838009 / 2361183241434822606848.

Run the input preparation and upper pass in RetainDelta §Reproduction,
then from the repository root run

```sh
python3 -I -B docs/reduction/scripts/RetainAudit2752.py "$B/menus"
python3 -I -B docs/reduction/scripts/RetainJoint2752.py "$B/hi"
```

The audit compares 176 catalogue histograms, 6435 roots, 2860 fee
tuples and 1464320 policy actions. The second command compares each
binary64 endpoint as an exact rational, checks the budget and checks
the named LocalFour references in source. Neither command constructs
the per-load Lean proofs.

## Natural terminal

Use [Radius.measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean).
The first two measured terms vanish by forwardRate. Write L for
Radius.Reuse.Later. All entries below are billionths.

| q | Supplier | Total |
|---|---|---:|
| 3 | L.paidThree | 350957700 |
| 4 | L.paidFourOnce | 54626071 |
| 5 | L.FiveCandidate.paidFive | 976935797 |
| 6–19 | L.joinedBound followed by the width totals | 30101067902 |
| 20–28 | joined = measured with late flight and widths | 73612818956 |

For q = 6,…,28 use [WalkPort](WalkPort2752.md) at t = q−1.
Apply L.joinedBound t followed by walkQ. Through 19,
L.joined_eq_sum supplies the eight subtotals at settingsAt t.
Above 19 Radius.Sources.joined_large gives joined t = measured t.
Use Reuse.flightUpper grid validated with Check and ready at the
late cuts, then L.entire, before pricing the subtotals. The
[Spill replay](scripts/Uniform2754WorkerThreeSpill.py) for 20–28
passed 4050 comparisons, with 2640 differences if the two ceilings
are combined. Retain both. The 69 width receipts and 162 stage
pairs are still formal inputs. The checker prints the 28-entry
terminal vector. Sum the measured bounds with Finset.sum_le_sum.

## Fallback

[RetainObligations](RetainObligations2752.md) remains an alternative
using X = W.shifted and Adjusted.retained. With the same terminal
cap it costs F = 1177.594600426 before the fee and needs a larger
allowance. It is unnecessary for the joint physical link.
