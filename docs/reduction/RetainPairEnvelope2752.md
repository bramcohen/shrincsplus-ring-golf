# Separate rear maxima between the grouped row and the fee grid

## Approach

Start at the [split rational price](RetainSplit2752.md). Group the
rear masks only for K ≥ 5 or j+b ≥ 6. Keep one value for the empty
rear and one for the nonempty rears. Leave fine prices unchanged.

## Estimate

The intermediate upper bound is at least the exact split row. It
also lies below any nonnegative fee comparison that bounds each
applicable response separately in its own class. This permits the
[1016.573717 µG trial target](Uniform2754WorkerThreeGroupedPair2752.md)
without using that number
as a premise of the structural proof.

## Proof

Fix K,j,b,c,p and the number of recent survivors l. For each rear
class take the maximum of zero and the installed responses over all
triples (d,m,v) with m in first d and v in this class. This order
allows a later bound by maxima of individual menu coefficients.
A proof of such a bound only needs to cover admissible triples.
In particular a nonempty rear never has to cover the unit rear.

D(v) is a maximum starting at zero. Multiplying by D(v) preserves
the response inequality. Summing gives D(∅) times the empty
maximum plus the sum of the nonempty D(v) times their maximum.
All higher multipliers are nonnegative. They are the peak of the
two flag charges, binomial coefficients, assignment divisors
and counts of weighted subsets.

At the prefix use the installed account on sound states. Each
reachable charge is nonnegative by the account bound. When the
true flag would violate soundness its charge is zero. Induction
thus carries the comparison through each earlier choice and the
root mixture. Keep widths separate in the rational calculation.
At steps one and two use the exact [width product](RetainWidthProduct2752.md).
At steps three through six the installed rates are bounded by
31/30, 481/480, 1 and 1 respectively. The rounded evaluation is
a subsequent comparison.


## Interface

In the `Retain2752` namespace use `zRow_le_groupedPairRow` for the
comparison with the installed account. To bound a coarse entry use
`rearPeak_le` with `true` for the empty rear, `false` for each
nonempty rear. Both take a nonnegative upper value and a proof for
every allowed first mask and rear mask in that class. In a fine
entry use `splitRear_eq` to restore the original sum. For a common
suffix after the second step see [late rates](RetainLateRates2752.md)
and [width pooling](RetainWidthPool2752.md).
