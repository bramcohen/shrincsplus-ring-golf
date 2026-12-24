# A single budget for the late deep terms

**Paper result, 24 December.** One inequality suffices for the
`high` input of [Dependencies](Uniform2754WorkerThreeDependencies.md).
The [calculation](scripts/Uniform2754WorkerThreeDeep.py) prices
all 3,261 projected complete cells and 608 additional complete
cells. The [partial calculation](Uniform2754WorkerThreePartial.md)
uses the same 814 prefix rows and bounds all 622 partial events.

| Complete or partial term | Ticks |
|---|---:|
| Projected complete cells, dates 26 through 32 | 17,294,963 |
| Fine and coarse partials, dates 26 through 33 | 16,701,147 |
| Additional complete cells, dates 33 through 39 | 42,265,859 |
| Total | **76,261,969** |

Write B for a proven early price and H for the remaining 2,176
late complete cells, both in ticks of 2⁻²⁰ µG. Assuming the ordered
and terminal inputs in §2, the sufficient test for 1,012.982 µG is

    B + H ≤ 978,609,388.

[Early](Uniform2754WorkerThreeEarly.md) and
[Guard](Uniform2754WorkerThreeGuard.md) give paper bounds of
395,776,955 and 117,446,618 respectively. Their sum is at most
**513,223,573 ticks**, leaving **465,385,815** in this test.
The grouping, common selector, reserve, `DeltaPriced` and
`OneTerminal` hypotheses still apply. No positive price is booked.

All short source names have prefix `Uniform2754` unless stated
otherwise. The accounting route is the one at
[the endpoint revision](https://github.com/bramcohen/shrincsplus-ring-golf/tree/d5cef1eb53ea917d6196e2d0ccce8dc8ab9100f6/src).
Line numbers in §5 and numerical inputs in the programs refer to public main at
`ee113a28c82b35999ca111387cd6ee0c3fd856c2`. The selector,
ordered tick and reserve conventions required of any port are
explicit in §4. Write T = 2²⁰.

**What is on main?** At that revision the endpoint route needs
additional lemmas absent from main. The separate endpoint revision
provides [`BeforePaid` and `poolFinePaid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d5cef1eb53ea917d6196e2d0ccce8dc8ab9100f6/src/Uniform2754OrderedBeforePaid.lean#L18-L30),
[`deltaTotal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d5cef1eb53ea917d6196e2d0ccce8dc8ab9100f6/src/Uniform2754OrderedDelta.lean#L26)
and [`netDelta` and `DeltaPriced`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d5cef1eb53ea917d6196e2d0ccce8dc8ab9100f6/src/Uniform2754OrderedDeltaCell.lean#L21-L29).
The main-branch `OrderedNet.NetPriced` (23) is the corresponding
condition with zero δ. Its statement supplies no price witness.
On main, `OrderedWidth` 80–82 states `OneTerminal` and gives
`last_of_one`. The reduction `OrderedPinPhysical.one_of_scalar`
(49) still needs `OrderedPinCap.Scalar` (44).

Main also has the grouping theorems used below and the reserve
total in `OrderedDebitLedger.total` (57), conditional on its
physical and skip bounds. Matching all 125 rational weights to
the input and splitting the reserve into its three columns are
script checks. In particular `WorkerPriceBridge.proj_bounds` (30)
does not identify the selector with the data partition. All
claims here that need those identifications are conditional.

## 1. What changes between the two deep estimates

Put D = 10⁶ · `largeBill (during deepRate)`. In `HighSourceBill`,
`billIdentity` splits D at j = 26. It regroups the **after** sum by
`dest`. The previous 1,361 route in `HighSourceJointLedger.repriced`
uses the following raw tick totals. The three source files in this
calculation are byte-identical to their versions at
the main revision above.

| Width | Complete before reduction | Reduced complete | Gap | Prune | After |
|---|---:|---:|---:|---:|---:|
| 16 | 222,216,196 | 173,779,786 | 13,692,279 | 11,073 | 473,875,914 |
| 32 | 614,760,695 | 486,994,078 | 7,982,460 | 8,170 | 252,844,276 |
| 64 | 16,498,042 | 14,970,743 | 225,730 | 585 | 2,379,248 |
| Sum | 853,474,933 | 675,744,607 | 21,900,469 | 19,828 | 729,099,438 |

There are 129 active inputs and one extra table entry for the
endpoint 77 at width 64. Its late 53 ticks count. Substituting
the 55 overrides in `reduced` gives

    (697,664,904 + 729,099,438) / T + 28,287 / 10⁶ + 6,528 / 2²⁴ ≤ 1361.

This uses `EarlyQuote` and its cover at every load, a comparison
of its complete component to the reduced quote, `LateBound` on
each grouped end bill, and a sum bound on the extras. A checked
sum of the right sides does not supply these comparisons.

There are smaller conditional prices in `HighSourceOrbitSpare`
86–101 and `HighSourceOrbitTrade` 97–113. The two `priced` lemmas
still require the per-load early quotes, credited complete
inequalities, grouped late bounds and correction sum. The following
table separates the **implied** sums before that correction. It uses
the tick totals in the four displayed proof scripts, the public
`allocation` and the 15 late credits totaling 33,796,144. None of
these credits exceeds its late entry. Consequently the natural
subtractions in `optionRow` remove exactly that amount when enabled.

| Price lemma | Implied early | Late | Ceiling in µG |
|---|---:|---:|---:|
| `lateOnly` | 358,112,231 | 695,303,294 | 1005 |
| `earlyOnly` | 309,686,066 | 729,099,438 | 991 |
| `allThree` | 309,686,066 | 695,303,294 | 959 |
| `averagedExtra` | 311,812,680 | 695,303,294 | 961 |

The main tree omits the generated `HighSourceOrbitPrices` import.
The script checks the subtractions in this comparison. It does
not reconstruct that import or verify the four fit proofs. Those
ceilings need much smaller early bills than the example B above.
The comparison below instead gives one budget for the actual late
terms. Another valid early estimate could be substituted with its
own correction. Taking a minimum across incompatible covers of the
same early term is unjustified.

## 2. A scalar sufficient condition

Here is the paper statement. Use the actual `piece` and
`occurrenceCost` of the accounting route, on one and the same
population. Load n = e+1 for an endpoint index e. A fine group
has `AtBy fineDest k e` and dates 26 through 31. A coarse group
has `AtBy HighSource.dest k e` and dates 32 through 43. Use the
group weight w = `weightBy` of the corresponding destination.
All end sums below are over the active groups, hence w > 0.
A complete row has nine class indices m = 0,…,8, with size
label s = m+3. Each counted cell includes its class index.

Use `Link.Cell` from `HighEndpointLink` and the selector `proj`
of §4, with the same argument order as `WorkerPriceBridge.proj`. Call a reviewed cell ordered if `¬ proj`.
Write J = P + R for the sum in ticks of the following **actual**
quantities. Each entry has its own multiplier T w.

| Term | Domain | Number | Unweighted quantity |
|---|---|---:|---|
| P | Reviewed and projected | 3,261 | `piece k n j m` |
| R, fine partial | All fine groups, 26 ≤ j < 32 | 558 | `occurrenceCost (partialAt j 11) k n` |
| R, coarse partial | All coarse groups, j = 32,33 | 64 | Same partial cost |
| R, other complete | All coarse groups, j = 33…35 with m ≥ 4, or 36…43 with any m | 2,784 | `piece k n j m` |

There are 93 fine and 32 coarse groups. The review takes all
classes at j = 26…32 and classes 0…3 at j = 33…35. It covers
93·6·9 + 32·(9 + 3·4) = 5,694 cells, including 2,433 ordered.
The other complete count is 32·(3·5 + 8·9). The partial costs
are separate charges, even at dates with a complete price.
This follows directly from `HighEndpointFine.partBill` and
`partLe`. At j ≥ 34 that definition adds no partial cost.

**Assume** the following three inputs.

1. An early bound in ticks B on the sum of `weighted before`
   multiplied by T. One way to get it is `BeforePaid G` and
   `StartBound S p₀` with S+G totaling at most B. Here sums of
   tables run over k and n = 1,…,98, zero off the chosen support.
2. `DeltaPriced` for the same ordered cells, selector and ordered
   prices as used here. In particular the schedule in the net
   inequality is the schedule used for its exceptions. Write O
   for the sum of `endTicks` on ordered cells only.
3. `OneTerminal`, so `last_of_one` supplies `LastEight` for the
   physical clipping bound. The three columns in the end reserve
   must be those for the grouping and omitted-event conventions
   in `OrderedDebitLedger`.

Then the following inequality holds.

    T D + 1,851,151 ≤ B + O + J + 1,886,773 + 993,375.                (1)

All projected prices in P have to cover the full projected
cost, including any omission in their own construction. Similarly
R includes the full cost of partials and of the other classes,
including guards. If a separate debit is needed to pass from
a proposed price to that full cost, add it within J. Using a
weaker grouped bound for J is allowed. No further subtraction
for the same debit is allowed.

## 3. Proof of (1)

**Split.** Apply `billIdentity` and `groupedSplitBy fineLifts
destLifts`, as in `OrderedBeforePaid.poolFinePaid`. Bound the
early part by B/T. In the example of input 1, use
`BeforePaid G` to bound the actual early term by `fullPrice`
plus the gap, `startLe` with `StartBound.cover` to pass from
`fullPrice` to `startBill`, and `StartBound.cost` to bound that
term. Inactive loads give zero. This argument also works with a
direct sum bound B/T, since the early sum has already separated.

For the other two parts, apply `HighEndpointFine.endBy` with
the actual complete and partial charges. Its component inequalities
hold by equality. This step uses the physical lifts to group
**both kinds of charges** at the two chosen destinations. They
are inequalities, so the endpoint sum is allowed to be larger.
Unfold `partBill`. The terms in §2 give J/T. The remaining terms
give the weighted sum of the actual ordered complete charges.

**Ordered cells.** Unpack `DeltaPriced` as (schedule, δ,
nonnegativity, limit, net). Set A = `discard schedule`. On each
ordered cell, `netDelta` states precisely

    w (piece − exceptions A) ≤ endTicks/T + w · [j < 32] δ.       (2)

Here `Link.physCost` is `piece` with its span expanded.
Rearrange (2) and sum over ordered cells. The first term sums
to O/T. The fine δ sum is at most `deltaTotal δ` since δ ≥ 0
and all endpoint weights are positive. That total is at most
993,375/T by the limit. The exception sum is exactly
`OrderedReserve.increase proj A`. Indeed `OrderedProgram.extra`
is the exception on the ordered review set and zero elsewhere.
Its two ranges in `increase` are 26 ≤ j < 32 and 32 ≤ j < 36.
These are exactly the possible ranges for the reviewed cells.
There are no exceptions to add to J in this step.

**Reserve.** By `last_of_one` and `overflow_paid` we have
`PhysicalBound proj`. By `schedule_paid` and `omission_paid`
we have `SkipBound proj A`. Use the same selector and A in
`OrderedProgramReserve.budget`. It gives

    T · increase proj A + Σ_{x ∈ reserveCells} ticks x 2 ≤ 1,886,773.

For the reserve inputs of §4 the three column sums are 30,860,
4,762 and 1,851,151. This proves (1). Equivalently, on each
row `splitBill` pays only the physical and ordered columns.
The projected column is on the left because this comparison
never pays for a projected exception. We pay the actual
projected quantity instead. `OrderedDeepBudget.deep_of_program`
drops that nonnegative column. It is unrelated to any allowance
outside this deep account.

**Where to port this proof.** An equivalent way to derive (1)
with input 1 in the start-and-gap form follows
`OrderedDeltaPool.pool_net_delta_paid`. Use these base price
functions in `programFine`.

* Take `p = p₀` below date 26. At coarse ordered cells use
  `EndTable.endPrice w`. Elsewhere in the coarse part take
  `p = piece`.
* Take `pF = EndTable.endPrice w` on fine ordered cells and
  `piece` elsewhere. Both last functions are the actual partial
  charge. Values at unused indices may be zero.
* Call `poolFinePaid` with `augmented proj A p` and
  `augmented proj A (revised δ pF)`. On ordered cells divide
  (2) by the positive weight. On projected and other complete
  cells `extra` is zero, and δ on fine cells is nonnegative.
  On early cells use `extra_none`. Both short comparisons
  are equalities.
* Apply `OrderedDebits.program` to `p` and `revised δ pF`, then
  `OrderedDelta.revised_program`. Both lemmas quantify over both
  price functions. In the base sum the weight cancels the
  denominator of `endPrice` only on ordered cells. The rest of
  the two late sums gives J/T.

This proof bypasses `ProjectedCells proj` at the previous prices.
It makes no change to the hypotheses of `deep_of_allocated`. The direct sum argument explains why no cut into
integer F, C accounts or extra 125 rounding ticks is necessary.
Using integer accounts instead is possible by taking one ceiling
per group, at a cost strictly below 125 ticks in total.

## 4. Weights, selector and remaining allowance

Use the active ranges 29…68, 29…72 and 29…73 at the three
widths. In `HighEndpointRegroup` 60–64,110–115, fine destinations
in 38…53 are the next of 40,44,49,53 and the other loads stay
fixed. For coarse destinations read `HighSourceTable.allocation`.
The weight stored in the calculation is

    T w L = T L · Σ_{q routed to n} 10⁶ npos(k) Load.common(k,q)
                                        · (2048/2045)^(n−q),

where L = `Load.unitCap k`. Here `Load.common` is the pooled
integer divided by 2^200. See `Alias29Pooled`, `Alias29Normalize`
7, `Alias29Heavy` 29, `Alias29HeavySum` 7 and `Short2755` 65–76.
The program forms all 125 rational weights from those pools and
checks each against T times the rational `weight` in
[the debit input](../../data/Uniform2754ChainRepairPhysicalEndDebit.csv).
Use the last three integer columns of that input as the reserve
rows. Use the same group and weight in the physical inequalities.

In [the end review](../../data/Uniform2754ChainRepairPhysicalCarrierStopEnd.csv),
the keys are (width,q,t,m) with q = n, t = j+1 and m the **size**
label s. Identify a projected key by equality of the strings
`used` and `projected`. All other keys have `used` equal to
`ordered`. There are no overlaps. This is simply a discrete choice
of partition. No decimal string there is evaluated as a price.
Use the integer `usedTicks` only at the 2,433 ordered keys.
Their sum O is 6,288,259. The complete projected charges in (1)
use fresh moments.

This is an explicit instantiation condition for §3. When using
`EndTable.endTicks` and `WorkerPriceBridge.proj`, establish that
their ordered ticks and selector agree with these choices. Also
check the three reserve columns. Those generated modules are absent
from the cited main. Alternatively use the inequalities of §3
directly with the stated values. No equality of projected integer
entries is needed. The script checks the exact keys and counts.

Eliminate the common column from (1). The total available to B+J is

    floor(1012.982 T) − 6,288,259 − 30,860 − 4,762 − 993,375
        = 1,054,871,357.                                             (3)

[Early §3](Uniform2754WorkerThreeEarly.md) bounds B directly.
With [Guard](Uniform2754WorkerThreeGuard.md) one obtains

    J ≤ 76,261,969 + 117,446,618 = 193,708,587,
    B + J ≤ 589,485,542,        T D ≤ 596,802,798 ticks.

For comparison the script also evaluates an older example.
Assume two disjoint complete start bounds 221,915,339 and 5,292,057
for active loads below 46 and at least 46. Add all 3,354 prefix
ticks, one for each of the 129 loads and 26 dates. With a gap
bound 501,217,897 including its tail this gives

    B = 221,915,339 + 5,292,057 + 3,354 + 501,217,897
      = 728,428,647,           J ≤ 326,442,710 sufficient.

This example would require the two start bounds on the correct
law and `BeforePaid`. The current calculation uses the direct
inequality for the first sum of (1). Do not add any part of
the example to that price.

## 5. Direct bounds for 3,869 complete cells

For each load and date use
[Prefix fold (2)](Uniform2754WorkerThreePrefixFold.md).
Write x for the vector `moments(n,Y⁺)` and
A_d = `Full.censusRow` at degree d. Thus A_d ≤ L x_d.
The same vector is used by [Partial (3)](Uniform2754WorkerThreePartial.md)
at the applicable dates. No extrapolation across dates is made.

**Dates 26…34.** For a set of size labels S the full sum of
the corresponding complete charges times T w is bounded by

    T w L (2n/2048) ·
      Σ_{c=0…2, d=0…n, s=min(11,c+d)∈S}
          M[c,d] (2 if s=11 else 1) x_d / 1024^c.                     (4)

Indeed `HighEndpointClassEightReview.classReviewCell` 256–265
applies for every class with n ≤ 77 and j ≤ 34. Instantiate its
populations, cover and upper bound from `HighEndpointCensusRow.massCensus`
and nonnegativity from `censusRowNN`. In `HighEndpointLink.reviewProjected`
108–114 the leaf denominator is 2048. The 234 entries of
[the marker input](../../data/Uniform2754HighEndpointMarkerExact.json)
agree with `HighEndpointMarkers`. By `HighEndpointCoverWired.genCount_eq_coeff`
55–62 they give the required `genCount` values. The size multiplier
is `markDouble`. Use A ≤ L x and nonnegativity. At j ≤ 32 round up
in whole ticks separately for each projected size label. At j = 33,34
use S = {7,8,9,10,11} and round the sum up once per group. These
are additional cells outside the review, since the four smaller
labels are ordered on those dates.

**Dates 35…39.** Put h = 45−j ≤ 10, b(h,d) = `count h d (−1) 0`
of `ChainLateProofCount` 11, and l = min(1,2n/2^h).
The set S is the five labels 7 through 11 at 35, and label 11
alone at 36…39. The bound, rounded up once per group, is

    T w L l · Σ_{3 ≤ d ≤ n, min(11,d)∈S} b(h,d) sizeFactor(d) x_d,    (5)

where `HighSourceDescription.sizeFactor` 43 is 1 up to 10
and 2 from 11 on. Here is why the smaller factor is valid
without a small-load hypothesis.

For a fixed target y unpack `massCensus` into the populations v_a,
their history sets P_a and a cover of `Full.prior`. Apply
`ChainLateProofMoment.mixture` 41–49 at size d with

    Q_a = Pr(P_a) sizeFactor(d),      rate_a = v_a.unit.

For its `each` premise take the given history, realization e
and list xs of length d. Since h ≤ 10, `ChainLateProofDegree`
9–12 gives `retain h d xs = xs` and `degree h d = d`.
Apply `ChainLateProofPopulation.upper` 34–38 using xs itself,
the identity inclusion, h ≤ 11 and j+h ≤ 46. It bounds

    Pr(P_a ∧ shape(xs)) ≤ Pr(P_a) sizeFactor(d) ∏_{u∈owners xs} rate_a(u).

Nonnegativity follows from `probNN`, the two cases of `sizeFactor`
and `Population.rateNN`. Thus `mixture` bounds `Pr(bySize d)` by

    |templates h d| sizeFactor(d) Σ_a v_a.mass d,

using the definition of `Population.mass` in `HighEndpointClassEightReview`.
The cardinality is at most b(h,d) by `OutsideTripleEdgeCounts.templateCount`
9–10 and `ChainLateProofCount.monotone` 18–19. The required sets
`sizes n h m` end at n since degree equals d. Finally apply
`ChainLateProofExterior.afterLeaf` 29–35 with `Full.prior`,
`Full.observed` and the prior conjunct of each complete class.
The resulting `leafFactor n (j+1)` is l. Interchange the average and
finite sums, then use the upper bound in `massCensus` once per d
and A ≤ L x. This proves (5).

To compute b(h,d), start at (previous,right) = (−1,0) with length
zero and count one. At right r < 2^h, generation i in [0,h) has
half-width s = 2^(h−i−1) and center 2s⌊(r+s)/(2s)⌋. Clip its
half-open interval to [0,2^h). By `Alias29CoverTiles` 8–14 and
`Alias29CoverBits` 10–11 this is the unique such tile containing
r. Its left endpoint must be strictly greater than previous.
On success advance to (r,right endpoint), adding one to length.
Count arrivals at 2^h and stop that path. The endpoint strictly
increases. This computes `HighSourceEnumeration.countAt 0 h h`
16–20 by induction on the remaining length. The independent
backward count builds all intervals by center instead. They agree
for all 375 height and length pairs used by the check.

## 6. Reproduction and remaining work

Use Python 3.11+, C++17 with unsigned 128-bit integers and Boost
headers. Run in this directory. The first command checks source
hashes, the old totals, Orbit subtractions, selector, weights,
marker coefficients, reserves and shape counts. The second runs
the grouped prefixes and prices only the complete part of §5.

```sh
python3 -IB scripts/Uniform2754WorkerThreeDeep.py --audit-only
python3 -IB scripts/Uniform2754WorkerThreeDeep.py --save-rows "$HOME/deep-rows"
```

Choose a new directory for the optional saved rows. With no
argument the calculation keeps them in memory only as needed.
Use `--rows` to replay a saved folder. The partial script can
also calculate both parts in one run, so there is no need to run
the prefix job twice. The raw integer outputs, including every
discarded amount, must have combined SHA-256
`79b02c9a1dc2a0bb79724e571ae40157e970fd224f9bdc75c5189dcd5f477aaf`.
The files are `k-n-j.dat`. Concatenate the 590 reviewed groups
in (n,j,k) order, then the 224 other groups in (k,n,j) order.
For weight W = T w L, let e be one plus the difference in binary
lengths of its positive numerator and denominator. Take cut
max(0,min(256,256−e−16)). The choice affects runtime and the
discarded amounts Dₜ in [Prefix fold §5](Uniform2754WorkerThreePrefixFold.md).
Its recurrence (4) gives E=Zⱼ₊₁. The allowance for the integer
profile vector is 2E by (1), and (2) bounds the moments at every cut.

The complete prices in date order are below. The last column is
from the full [partial replay](Uniform2754WorkerThreePartial.md).
At 36…39 the complete column covers only the final size class.

| j | Complete ticks in §5 | Partial ticks |
|---:|---:|---:|
| 26 | 12,694,300 | 12,892,186 |
| 27 | 3,881,689 | 3,456,006 |
| 28 | 346,881 | 250,653 |
| 29 | 119,405 | 79,478 |
| 30 | 33,265 | 17,912 |
| 31 | 10,587 | 4,482 |
| 32 | 208,836 | 361 |
| 33 | 28,793,020 | 69 |
| 34 | 8,414,925 | 0 |
| 35 | 5,057,785 | 0 |
| 36 | 33 | 0 |
| 37 | 32 | 0 |
| 38 | 32 | 0 |
| 39 | 32 | 0 |

With `--detail FILE` the script writes k, n, j, complete, partial
as space-separated decimal integers per group. The complete-only
run fills the last column with zero and has detail SHA-256
`2f4c07577fd3dde47b7f5ec1b8b6164dd3b3cd06cf7d190cdf7b9287b0c73e96`.
The combined run has the different digest in Partial. A saved transcript is optional. Its digest is checked before
reporting the price totals.

**Referee checks.** Check `groupedSplitBy` and `endBy` on both
types of charge. Verify the precise cells and denominator of
`netDelta` and the common selector and schedule for the reserve.
The numerical cap for δ cannot replace the physical inequalities.
Check `OneTerminal` and the early estimates independently.
For §5 check the extra classes at 33 and 34, the size factor
before enlarging any shape cost, the prior-event exposure used
by `afterLeaf` and the unit cap occurring once.

H consists of sizes 3…10 on 36…39 and all nine classes on
40…43, hence 32·(4·8 + 4·9) = 2,176 cells. Check the bound on
their **actual** sum times T w in [Guard §§1–5](Uniform2754WorkerThreeGuard.md).
Any omitted event would need its cost added once to H.
The 608 extra complete cells in §5
and these 2,176 exhaust the 2,784 other cells of §2. In particular
no part of (4) or (5) may be subtracted again when pricing H.
