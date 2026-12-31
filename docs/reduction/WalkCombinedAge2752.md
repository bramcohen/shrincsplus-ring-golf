# Combined Walk upper with pooled widths and panels

Use [WalkAgeCaps](WalkAgeCaps2752.md), [WalkFrontPools](WalkFrontPools2752.md)
mode zero, [WalkWidthCharge](WalkWidthCharge2752.md) and
[WalkProjectedPanels](WalkProjectedPanels2752.md). The last
regrouping is an exact rational identity and is not needed
to run this experiment. Let (a,b,t,j) give the two caps, the
tag threshold and the first common-width step. The rank
envelope uses cutoff 6 and shift 5, and the hot cap is one.

## Composition

At seven take the common tariff by the panel maxima, adding
coincident target weights before the broad maximum as in
WalkFrontPools. At each hot use apply the fee comparison at
late index min(1,late) to this positive panel formula. The
rank monotonicity is independent of the panel coefficients,
which remain nonnegative after taking maxima. The resulting
upper callback is positive in each hot and cold coefficient.
Use the hot projection and cold limits from WalkAgeCaps.
This last step holds at the same incoming x. The direct
start uses the original counts and tags, with the enlarged
rank and fees.

Induct backwards through each earlier step using the clipped
state invariant and the rank upper at that step. Width
replacement increases only the normalized variable spare
rates, and the saturated spare rows already use the common
rate. Prescribed starts use their true masses. Apply the
same comparison at start admissions and deposit into the
same upper state space. Sum with the original width weights.

For the numerical test keep all three evaluations distinct.
At steps j through 4 substitute both parameters of scale(16,step)
in the Walk evaluation, including the fresh start and deck
ratio updates, without changing the prescribed masses.
The numerator therefore has a different unit. Multiply
the old width_price applied to this new output by

    ∏_{r=j}^4 (D_r(u)/D_r(16))^q

before taking its ceiling. This exactly cancels the old
deck denominator and inserts the new one. The sum of the
three ceilings bounds the rational common-width computation.
Implementation with rounded pooled masses would need its
own numerical check. In particular the arithmetic identity
does not assert equality of differently rounded computations.

## Price

Use the scripts tree at 16e20263b. Set the positional
parameters once, then use the same six choices on each run.

    set -- 5,5,3,5 5,5,3,4 5,5,3,3 5,5,3,2 4,4,3,2 5,5,5,2
    python3 -I -B docs/reduction/scripts/WalkCombinedAge2752.py "$tree/docs/reduction/scripts" 12 0 "$@"
    python3 -I -B docs/reduction/scripts/WalkCombinedAge2752.py "$tree/docs/reduction/scripts" 12 7 "$@"
    python3 -I -B docs/reduction/scripts/WalkCombinedAge2752.py "$tree/docs/reduction/scripts" 22 7 "$@"

The second numeric argument is zero for original panels and
seven for pooling from seven. SHA-256 of the 18 reporting
lines beginning with the load, with LF, in this order is
`0803e603fbfb282cb1b86b095dbe94fd060157ab571acdee7660ea621c0afb4c`.
The experiment reused cached raw inputs and the same binary.
Within a run the terminal cache is cleared before each new
policy. Values below are increases over installed width sums,
in billionths of one μG.

| a,b,t,j | 12 original panels | 12 pooled | 22 pooled |
|---|---:|---:|---:|
| 5,5,3,5 | 20878535 | 20886713 | 1357295661 |
| 5,5,3,4 | 20907477 | 20915656 | 1359047870 |
| 5,5,3,3 | 21209735 | 21217913 | 1374785001 |
| 5,5,3,2 | 21756996 | 21765175 | 1401581675 |
| 4,4,3,2 | 25221807 | 25230111 | 4425132372 |
| 5,5,5,2 | 1601495 | 1609328 | 529516378 |

With 5,5,3 and pooled panels, moving the common pass from
five to two increases the q=22 bound by 44286014 in these
units. For planning use 5,5,3,2 with a guess of +33 μG
(23 times the q=22 increase rounded up to whole μG).
This exceeds the retained slack and would require a revised
[balance](LowBillTrades2752.md). This estimate could be
too low at large q. Use the 544-second rank product model
and 25000 extra bytes for width sharing, another 45000 for
the age comparison and projection and the existing allowances
of 95000 for rank and hot and 25000 for panel pooling.
The resulting 190000 extra bytes exclude replacing the old
evaluator. This is one **alternative** to the separate Walk
census trades. It does not earn their savings a second time.
The other loads, full resource totals and kernel checks remain
open.
