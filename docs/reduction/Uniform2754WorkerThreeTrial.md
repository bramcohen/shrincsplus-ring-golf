# Item 14 · one trial bound from the excess and mean columns

**Conditional paper proof, unrefereed.** The excess column gives a
shorter route through the nine windows. It suffices to prove the 84
cell bounds for the excess and mean, the common repair bill and the
high bill. This route needs neither a fee column nor a diagonal column.
It uses the *conclusion* of the existing nine funding checks. It does
not assert the hypotheses of `Window.boundOffAT`.

[Fourteen ordinary cells](Uniform2754WorkerThreeTrialMean.md) gives
a smaller sufficient set of inputs. It also recovers (2) and (3)
with the second line of (1) weakened to the **raw** mean ≤40000 μG.

## 1. Statement

Take [point2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPPoint2752.lean), with K=5713.
Write G=2¹²⁷, U=10⁶, c=[Alt131.c](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alt131.lean#L104), C=cG, s=5713/4002, b=s·0.78
and H(v)=(s·v−C)₊. The three numerical hypotheses are

    U · actualGrid.sumFee (fun p => p.value H)                ≤ 18903,
    U s · actualGrid.sumFee Load.linearFee                   ≤ 40000,
    U s · (actualHeavy.pooledCost + 2/10^16)                 ≤ 1150.     (1)

Here and below 1 μG corresponds to 1/(UG) in a probability bound.
Under (1), every [Window](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWindow.lean#L43-L71)
at this point, [pinned](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWitnessPinned.lean#L55-L57)
to these two tables, with q≥380688, satisfies

    E[trial.tape.mx] ≤ c + (18910 r + 1970 r²)/(UG),                    (2)
    p ≤ allowanceAt q.                                                (3)

Here r is the window's own rate. The expectation uses its own tape
law. In particular no argument identifies s with one of the nine r.

There is also a mixed conclusion. Let Q≥3 and q=Q−2. Assume the
[WitnessPinnedS](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWitnessFromRow.lean#L76-L89)
fields at d=6 with just the following change for the candidate.
In the weak field use [weakBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPPrice.lean#L98-L101)
with the probability of success in 2²⁵ attempts and 26 slots.
Then `actual ≤ ENNReal.ofReal ((Q/G : ℚ) : ℝ)`. See §§5–6 for
the shorter fuel, the raw mean and the exact payment hypotheses.
The original witness with its 2²⁶ probability works as well.

## 2. Which physical comparisons suffice

For each tier t and load n=1,…,28 let a be a uniform labelled bucket,
u=`Load.unitCap t`, V=s·u, A=`additional t a` and
X=`ordinaryMass t a`. By [allRegular](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29ContactsGridBase.lean#L15-L41)
the local regular amount is A+uX with A,X≥0.
For any test f, [tableSplit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29ContactsBill.lean#L11-L29)
applied to `p ↦ p.value f` and
[integratedValue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29ContactsGridBuild.lean#L34-L39)
give the sum over t,n of `commonPrice t (n−1)` times Eₐ[f(A+uX)].
Apply this with f=H. Pointwise,

    H(A+uX) ≤ s A + V (X−C/V)₊.                                      (4)

V is positive on the three tiers. For the mean,
[tableLinear](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29ContactsBill.lean#L55-L63) gives
Eₐ[A+uX] with the same weights. Thus for the
[ordinary grid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/docs/reduction/CandidateOrdinaryTables.md) the two
cell obligations, in dimensionless units, are exactly

    Eₐ[(X−C/V)₊] ≤ E(t,n),        Eₐ[X] ≤ M₀(t,n).

A common upper bound on the mean suffices for both on the 44 aligned
cells. On the other 40, use the positive part at the **live** threshold
and lane zero. See [Product root §5](Uniform2754WorkerThreeProductRoot.md#5-units-in-the-two-published-grids)
and [Product steps](Uniform2754WorkerThreeProductSteps.md) for the
law, units and remaining premises. At width 32 the threshold average
is (15+2·67)/82 · (82/149)C = C in lifted units. A fee evaluation at
b cannot simply be substituted for this calculation.

Multiply each entry by U·`commonPrice`·V. The two scaled sums are
at most 9190.958993358 and 27936.335913419 μG. Add the **same**
repair allowance M₁≥U s·`tableCost repairRate` once to each.
This follows directly from (4) and the equality for the mean.
The [combined receipt](Uniform2754WorkerThreeReceiptSum.md) gives,
even on its wider F and E allowances,

    M₁ ≤ 9711.805207765,
    L ≤ 18902.764201123,        M ≤ 37648.141121184.

Use [`lowSplit` and `coreSplit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Balance.lean#L14-L23)
to separate the two repair bills and the two cut high bills.
For the third line of (1) use the paired high at 4379,
the cut deep bill D and the high-load tail. With f=5713/4379,

    B ≤ f·109 + s·(520025277/2^20 + 168 + 2/10^10)
      ≤ 1089.996210041.

The premise for 109 is [within109](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754PairedHighIntegrated.lean#L33-L36)
with its slice checks, as in the combined receipt. The 168 uses
[high_point2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPPinnedBounds.lean#L55-L63).
Using [92](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPPinnedBounds92.lean#L30) also works.
In particular 2/10¹⁶ is inside the scale and the high-load tail is
paid only once. These deductions leave the common physical receipt,
including the repaired rate, and the actual cell comparisons as inputs.

## 3. Marginals, excess and pairs on one tape

Fix a pinned window. Write μ for its tape law, ν for its law of keys,
m for the masks, x for its nonnegative ordinary scores and N=2⁴⁰+w.cap.
For each place j put

    Xⱼ = s xⱼ,      Vⱼ = min(Xⱼ,2b)/G,       hⱼ = H(xⱼ).

The input [ordinary replay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754DrawPReplay.lean#L14-L22)
is an equality for *all* functions of the entire score vector.
By [same_draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754DrawPKernel.lean#L10-L14) the conditional
draw equals the reference one for any old carry. Use zero. This
changes neither ν nor the N draws. In particular no second acceptance
factor enters the conditional law.

For fixed key k let n be the full vector of counts after rolling its
mask law N times from zero. Let Tⱼ(g) be zero off the allowed set and
otherwise `g₀.test g (tier j) (n j)`, where g₀ is the pinned grid.
By [TableLaw.marginal and binary](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29Trajectories.lean#L38-L74),

    Eμ g(xⱼ)       = Eₖ,ₙ Tⱼ(g),
    Eμ[Vⱼ Vₗ]      = s² Eₖ,ₙ[Tⱼ(g*) Tₗ(g*)]        (j≠l),
    g*(v)          = min(v,2·0.78)/G.

The first line holds for g vanishing at zero and nonnegative on
nonnegative arguments. Indeed the conditional uniform body gives
one bucket average for the first line and a product for two different
coordinates for the second. Both factors are inside the same outer
average. The factor s² uses [lit_scale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754HeaderPScale.lean#L23-L27).
In particular both marginals of this product use the same clipping
rule. No independence of the unconditional scores is needed.

* **Excess.** H vanishes at zero and is nonnegative. From the first
  line, [mixture](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29Grid.lean#L32-L49) covers H, then
  [rescale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29Totals.lean#L22-L36) bounds the row prices
  by r times common prices. This is exactly
  [tail_bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPTail.lean#L45-L70), since
  `base_eq` is C=cG. Thus Eμ Σhⱼ ≤ r·18903/U.
* **Clipped mean.** Apply the first line with the identity, then
  `Mixture.ordinaryMean` and `rescale`. Multiplying by s gives
  Eμ ΣXⱼ ≤ r M/U with M=40000 permitted by (1). In particular
  0 ≤ Eμ ΣVⱼ ≤ r M/(UG).
* **Distinct places.** Apply [Reweighted.tape](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29Distinct.lean#L95-L106)
  to `lit width x`. Its census, mask and rate hypotheses are the
  fields of m, its grid test is good by `Grid.good`, and the two
  replay hypotheses are the equations above before scaling.
  [joint_scale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754HeaderPScale.lean#L49-L58) gives
  Eμ Σⱼ≠ₗ VⱼVₗ ≤ (1+1/U)(Eμ ΣVⱼ)², with **ordered** pairs.
  [meanOK3_D](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPMeanOK3.lean#L37-L77) already
  proves this and the clipped mean together.

To combine them, C≤2b implies min(c,Xⱼ/G)≤Vⱼ
([hV_ok_5713](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPMeanOK4.lean#L113-L117)).
Write dⱼ=min(c,Xⱼ/G), so Xⱼ/G=dⱼ+hⱼ/G. Let D=Σdⱼ.
For fixed D, merging two entries strictly between 0 and c into their
sum capped at c and the remainder increases the sum of squares.
Iteration leaves k copies of c and at most one value t in [0,c),
with D=kc+t. For k≥1,

    D²−kc²−t²−2c(D−c) = (k−1)(k−2)c² + 2(k−1)ct ≥ 0.

The case D<c only needs nonnegativity. Increasing each dⱼ to Vⱼ in
the cross terms gives [meanok_pointwise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPMeanOK.lean#L59-L85),

    max(c,ΣXⱼ/G) ≤ c + Σhⱼ/G + (Σⱼ≠ₗ VⱼVₗ)/(2c).

By [combine_C](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPMeanOK4.lean#L78-L106) the last
term has mean at most r² P/(UG) for

    P = (1+1/U) M²/(2 C U) ≤ 818.750818750 ≤ 820.

This explains why the column can use the threshold C even though the
live pair clip ends at 2b.

## 4. Paying the trial and the nine windows

For the header e, [hF_point2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPHeaderWindows.lean#L51-L60)
applied to the window's `hdr` gives

    U Eμ Σeⱼ ≤ U·30980811/151000000000000 = z ≤ 0.205170934 ≤ 1.

The header is already at the candidate scale. For the high scores y
convert `large` to the old conditional draw as above. Apply
[HighLaw.aggregate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29HighReplay.lean#L72) followed by
[Charges.total](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29HeavySum.lean#L40-L49). Then

    Eμ Σ(s yⱼ) ≤ s (r²·actualHeavy.pooledCost + 2/10^16)
              ≤ r²·1150/U,

since r≥1. Add these two estimates to the ordinary bound using the
window's pointwise `point`. With 18903 r + 1 ≤ 18910 r and
1150 + 820 = 1970 this proves (2). For the older
[M₁ arithmetic](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752M1.lean#L123-L143) this identifies
L, M, z, B and P. Indeed M/s≤40000, B/s≤3200, B+P≤1970 and
L+z+B+P≤20880. The stronger (1) controls the actual row inflation.

For the candidate use the [proved funding choice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPFundedOffPoint36.lean#L37-L54).
The [nine row checks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPointG.lean#L65-L99)
give [the bridge to validity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPointG.lean#L135-L144)
its last input. They supply the funding hypotheses. Comparing (2)
to the funded amount remains a separate inequality, proved below.
The parameters matter. [`windowOffset_5713`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWindowOffset.lean#L83-L98)
uses cap 22451 and heavy 3200. [`validAtOff_point2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPoint.lean#L161-L163)
uses cap 21423, heavy 1850 and [weight 28/100](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPoint.lean#L136).
Here `validAtOff_point2752_36` uses cap 21150, heavy 1150 and weight 36/100.

In μG the pool in [availableOff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWindowOffset.lean#L55-L56)
is 20000 r + 1150 r². The deficit of this pool against (2) is
r(820 r−1090). The remaining terms in `availableOff` are nonnegative.
In particular 0<Dpt w≤b by the [offset cases](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPFundedOffPoint.lean#L100-L134),
`Cap.F w` is nonnegative, and the [shift](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/MomentMean.lean#L14)
is a sum of squares divided by 4·Dpt w.

* Rows G–K have r≤1.222, so the pool alone suffices.
* Rows L–O have Dpt w=b. Here r≤3.114, so the deficit is at most
  4558 μG. Write m=max(C−b, r·40000/U). Since b∈[1.11,1.12],
  C≤0.98 and m≥0.04, the shift contributes at least
  U·0.17²/(4·1.12) ≥ 6450 μG.

Hence (2) is at most c + `availableOff`/G on every row. Use
[funded2754Off](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPFundedOffset.lean#L86-L110) with
`validAtOff_point2752_36`, the trial, entry, low, edge, this mean
bound, early and pay. This gives `loaded q p ≤ q/G`. Since q≥100,
apply `ceilingIff` as in
[Window.boundOffAT](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWindowBoundOffsetATrue.lean#L37-L45)
to obtain (3). The 19573 in the funded formula is a parameter of
its **upper bound**. No price has been equated to it.

## 5. Raw mean, early marks and short payments

Write a(K) for the selected acceptance, a₀=a(4379) and a=a(5713).
By [full_mass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754DrawPScale.lean#L20-L31) and
[acc_lin](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPInterval.lean#L72-L75),

    a = s a(4002) = (5713/4379) a₀,
    a(K) = (2^18 · 4992 · 2160) · 2^52 · 255^15 · 16773 · K / 2^256.

The tag count 75723 enters the fit test K·75723=432605499. It
does not multiply any of these acceptances.

Take a bookkeeping regular allowance of 18910 and high allowance of
1150 for [ledger_point2752LP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPLedgerPoint2752LP.lean#L20-L38).
Their sum is ≤22400, the high allowance is ≤3200, and (1) supplies
both price premises. Because s≥1 and the raw prices are nonnegative
this implies their unscaled bounds. The other fields are `lowPos`,
`abovePos` and `rangeCover`. This [ledger](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPLedgerP.lean#L26-L36)
has no direct-fee premise.

The raw estimate used for the early marks is a separate first moment.
Apply [scaledMeanS](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPAverage.lean#L108-L132) with scale aG,
the preceding raw bounds, `localPrice`, nonnegativity and the raw
`headerOK`. The endpoint inequality, after multiplication by UG, is

    r·40000 + 1 + r²·3200 + UG·Cap.F w ≤ U a(4002)/(4a).               (5)

This is [meanCapEnds_5713](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPMeanCap.lean#L35-L45).
The argument bounds the raw unmaximized score and uses the lower
coefficient a(4002)/2 from `compare_mean`. Cancelling it gives

    Eₖ average(keyₖ,2^40+w.cap) ≤ 1/(2aG).

The reserve 1 in (5) belongs to this raw calculation. The header in
(2) was bounded directly at the live scale. For a general admissible
row use q≥380688, w.lo≤q or w=tightG, and q≤w.hi, as in
[earlyLP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPEarlyLP.lean#L35-L45).
The live bound implies the historical 1/(2 a(4002) G) by
[raw_of_live](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPMarks.lean#L50-L60).
The mark estimate uses this direction. For q≥2⁴⁸ take w.cap marks
and `markRegular`. Below 2⁴⁸ the row is G, use eight marks,
the folded prefix estimate and `markShort`
([early_bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPMarks.lean#L112-L149)).
For the short and weak branches, [scaled_avgLP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPCleanLP.lean#L29-L50)
can instead take q=w.lo and a finished policy. At G this gives
`short_meanLP` for any key law, and at O on the bare reference key
it gives `cleanLP` for `Weak.Nmax`.

Use [shortWeak_5713](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPInterval.lean#L150-L161)
with d=6 and weak coefficient 2.8688. The following bounds are
rounded up after the exact comparisons. The S and W expressions
are multiplied by G. Write ρ=`Weak.ratio` and τ=`Weak.tail` as in
[WeakTilt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/WeakTilt.lean).

| Quantity | Upper | Limit |
|---|---:|---:|
| 380688·a | 5.026850845 | 6 |
| C + 22·9·16/(2a₀(2⁴⁰+1024)) + G/2³⁴⁴ | 0.977241574 | 0.99 |
| C + ρ⁹⁴/2 + aGτ | 2.868541309 | 2.8688 |
| ρ⁹⁴/2 + aGτ | 1.891442072 | 2 |
| 16·9·17·2/(a₀·Weak.Nmax) + G/2³⁴⁴ | 0.000412996 | 0.1 |

Also 2.8688+0.1≤0.99·2.999. The last two tests and the nine
`end_fee` tests are in [FinalPWeak](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWeak.lean#L33-L75).
For 1≤q<380688 take the short witness key on a singleton law.
[short_price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPCases.lean#L57-L85) bounds its
`shortBill` by `allowanceAt q`. Here q+8≤9q and the folded mean
uses the key at 2⁴⁰+1024.

## 6. Fuel and the mixed conclusion

There are two appearances of fuel. Changing only the weak power
in the numeric check would leave the sample in the posted game
at the old fuel.

**Tape.** Take T=2²⁵ in both `params` and `tapeSample` in the
[external definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29External.lean#L42-L69) and in
the corresponding [joint counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29ExternalTrial.lean#L14-L36).
Use this same T in every occurrence of the sample, including
[posted and split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Alias29ColumnStopped.lean#L26-L62).
The following argument explains the paper specialization.

1. For each fixed key, `blind` draws the two lists b₀,e₀ first.
   Summing out the subsequent run preserves their product law for
   every T by [blindTapeLaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/RootEarlyBlind.lean#L14-L45).
   In particular the trial used to apply (2) is the trial at T.
   There is no comparison of two run histories at different fuels.
2. On these lists [law_draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754DrawPLaw.lean#L46-L76)
   identifies the uniform live-answer draw. Collect one draw at
   a time and induct on the list length, as in
   [collect_law and all_collected](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754DrawPBatch.lean#L41-L103).
   A signed test follows by subtracting its two nonnegative parts.
   This proves [ordinary and high replay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPReplay.lean#L38-L64)
   and the header identity at T. The pointwise price split uses only
   the realized list, by [point](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPRowTape.lean#L90-L115).
   The weak draw has its own [live law](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPSetEvent.lean#L21-L54).
   The density means on both sides use the same summation over the
   run for fixed lists.
3. For each early mark the indicator on those lists is independent
   of the subsequent run given the lists. Apply
   [prefixOmitted](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/RootPrefixOmit.lean#L32) with the T configuration
   and the coverage calculation for the retained prefix. This
   gives the one-mark estimates of
   [long](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPMarks.lean#L67-L92),
   [short](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPMean.lean#L102-L127) and
   [weak](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPSetFlags.lean#L20-L47).
   The **count** can depend on the run. Use `tapeCount T` from
   [RootEarlyBlind](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/RootEarlyBlind.lean#L21-L35), which supplies
   the same factorial moment bounds for this count. Combine the two
   estimates by the pointwise mark and terminal inequalities. They
   do not require the marks and the count to be independent.
4. Thus [rowWindowLP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWitnessFromRowLP.lean#L41-L56)
   with this sample yields the required pinned window on a strong
   long row. Its pay field is `split_trial`. For the posted comparison
   use `split_le` with permitted list size 2⁴⁰. On the short row
   use permitted size q, cap eight, the per-query bound
   q·a≤6 and [postedShortRaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalPPostedCap.lean#L25-L64).
   On the weak row [postedChoose](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPPostedPay.lean#L68-L95)
   takes cap eight through q=2⁴⁸ and a covering tight row above it
   for q≤2¹²⁷. The corresponding bounds use `Stopped.bounds`,
   the density and early estimates above.

This constructs the trial comparisons from the corresponding posted
payment premises. The fixed-fuel definitions on the cited revision
use 2²⁶. A Lean specialization at 2²⁵ would have to pass T through
these sample types and proofs. The reference-key computation of
`scaledMeanS` can stay at the old fuel since its conclusion concerns
only a key and a list length.

**Weak retry.** The [candidate scan](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPScan.lean#L162-L166)
has a lower bound with arbitrary natural fuel. For usable failures
and any carry t put

    x = prob point2752 h t T (f.top,∅) 26.

Use `lower` with r=21 since [usable](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/MomentKeyMass.lean#L19-L22)
gives |f.top|≤5. The rate and tilt inequalities are
[advance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPScan.lean#L72-L107).
The [allowance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalScan.lean#L59) gives

    1−x ≤ (1−1/120000)^T + (1/8192)^21
        ≤ 2^−389 + 2^−273 ≤ 2^−272.

The second inequality drops the nonnegative (1/32768)²⁶ from
[perRequest25](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/RetryBudget25.lean#L19-L40). At T=2²⁶ the same
estimate is [once_5713](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPScan.lean#L220-L231).
More explicitly, follow [`Scan2754P.once`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPScan.lean#L220-L231)
with 2²⁵ in both the definition of tries and the application of
`lower`. In the bound for the R power use `perRequest25` after
dropping the D power as above. This is a paper specialization.
The tree has a [point-free `onceShort`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754FinalRetryShort.lean#L23-L37)
and a [search `batch25`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ExternalRetryShort.lean#L19-L25),
both marked UNTESTED. Their statements concern different scans.
Neither specializes the point-indexed sample law.

The scan is between zero and one by induction as in
[nonnegative](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPScan.lean#L147-L160) and
[atMostOne](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPUsable.lean#L58-L72).
The weak posted charge therefore adds the nonnegative 1−xⁿ, with
n≤2⁴¹. For q≥1 this is bounded by `allowanceAt q`/1000 by
[retry_limit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2754FinalWeak.lean#L47-L55).
Keep this same x in the witness payment. A bound on the longer
scan alone does not provide that payment.

Finally follow the case split of
[witnessedOffAPinnedSTLP](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPWitnessOffsetAPinnedSTrueLP.lean#L51-L73).
For strong keys use (3) or §5. For each usable non-strong key take
the witness row, carry and number of requests. With `cleanLP`, the
size and early conditions of the weak field and the x above,
[WeakCase.bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Uniform2752FinalPJoin.lean#L80-L101) gives
three times the allowance. For unusable keys keep the unit bound.
Use the unchanged law, unit and bridge fields in `mixed_horizon`.
This proves the stated mixed conclusion. The law of failures and
the comparisons from program payments to the witness, including
the bridge, are separate obligations.

## 7. Exact checks

Run the [checker](scripts/Uniform2754WorkerThreeTrial.py) from this
directory with Python 3.11 or later and assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeTrial.py
python3 -IB scripts/Uniform2754WorkerThreeTrial.py --src ../../src
```

The second form also checks the row literals, offsets, fire charges,
funding parameters and selected retry definitions against the cited
source layout. The [rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/AllRows.lean#L15-L17) use
[these windows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Windows93.lean#L37-L63).
By [rowData](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/High.lean#L14-L27) and
[Second.fire](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f8ba61dbb42442878c53c84cf9cf4d2a041b03c1/src/Second.lean) the nine UG·Cap.F w values
are 100 through L, then 118, 194 and 346.

Each margin below is rounded **down** to whole μG after subtraction.
The first compares U·`availableOff` to (2) after removing c and
multiplying by UG. The other is the margin in (5).

| Row | r | Trial margin | Raw margin |
|---|---:|---:|---:|
| G | 1 | 1622 | 131825 |
| H | 1.011 | 1636 | 131315 |
| I | 1.035 | 1658 | 130197 |
| J | 1.093 | 1827 | 127483 |
| K | 1.222 | 1819 | 121367 |
| L | 1.464 | 8470 | 109607 |
| M | 1.884 | 9327 | 88289 |
| N | 2.425 | 10243 | 59113 |
| O | 3.114 | 11076 | 19189 |

With `--src` at `f8ba61dbb42442878c53c84cf9cf4d2a041b03c1`,
Python 3.11 and 3.14 produced identical stdout, SHA-256
`585f37db5eb12c151de6316f525e11e4db00c3d743ae883629c192d3071e4394`.
The checker reads the ordinary ceilings and receipt constants from
[ReceiptSum](scripts/Uniform2754WorkerThreeReceiptSum.py).
See [its replay](Uniform2754WorkerThreeReceiptSum.md#4-replay)
for the separate grid checks.
