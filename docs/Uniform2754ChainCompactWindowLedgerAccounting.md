# Exit-sensitive prior prices and terminal accounts

All local module names here have the prefix `Uniform2754ChainCompactWindowLedger`. All amounts are μG. Smaller is better. The reference is the standard lag-15 A−D+E high calculation at the 8/16 grid in LagBands, without the separate q28 narrowing. Values are floating-point scenarios for the indicated model. There is still no whole-game certificate.

## Corrected physical event

A schedule that records positive centers but omits a prescribed departure cannot charge that departure as an independent half. Exits at u require the opposite turn. This adds one condition to each affected helper. A previously free interval of 11 turns ending at site u+11 consequently has only 10 free turns if the exit was unassigned. If the owner was assigned at u, Schedule.span already gives at most 10.

At a site with any departing centers, assign the least departing label. At all other sites keep the earlier direct-owner rule. A leaver visits the sibling, so is a valid owner even when an earlier rank winner continues with the center. Do not require rank losses at that site. Every leaver is already direct, so silence terms there vanish without any rank filter. There are at most (number of leavers − 1) positive excess labels at such a site. The subtraction is natural-number subtraction. The same subtraction applied to the total exits in a four-slot word upper-bounds the sum of the per-slot excesses. Every positive excess needs at least one exit at that slot, so at least one subtraction is available.

`Preferred`, `PreferredRates`, `PreferredActual`, `PreferredSplit` and `PreferredPosted` checked in Lean with `Uniform2754ChainExitPreferred` and `Uniform2754ChainExitLifetime`. The terminal analysis uses the same priority as the physical schedule. It retains exits at 35 as potential exposure. `PreferredLedger.postedBill` consumes actual per-row payments for all attained nonempty schedules, plus a final sum bound. The row payments and that sum are hypotheses. `Depart*` provides the older all-exit alternative before owner reassignment.

## Prior word pricing

For load q and m possible extra labels, write

    L = 1/127 + (1+m)/255 + (q−2−m)/511
    R = 1/255 + (1+m)/511 + (q−3−m)/1023
    B(m) = L R
    G(m) = L−1/511

`Fees` and `Price` bound the exact ordered pair sum by B(m) + G(m) times the count of next-slot activations, with B(m) added once. The displayed expressions use rational subtraction. For nominal rates b,g in probability units the multiplier is max(1,B(m)/b,G(m)/g). `Uplift` bounds a product by a finite max over all allocations of at most r total extra labels over p affected slots. `Telescope` bounds r by incoming centers plus arrivals less outgoing centers in a word. `Partition` checks the product over the five words of length four translated by 10 positions and clipped below j. Turn positions below 10 have no extra exposure. The general Lean partition counts every exit. Changing this to excess exits only needs the unassigned refinement above in the charge inequality and the telescope. It is used as a numerical refinement in `Ratios` and `Compat`.

For a cap of two, choose the upward 1/65536 roundings of B(2) and G(2). `ComparisonGrid.csv` uses these throughout the no-middle calculation. It includes the prior-only grant rebate computed at the new prices. Its combined reduction of 59.578345 includes a pinned interior component. `Comparison.csv` is the historical fixed stride-16 comparison, not another saving.

For mixed cases, retain b=2/1024 and g=36,48,64 divided by 1024 across the original bands. These dominate B(0), G(0) at every load. Charge the word multiplier at r equal to the number of exits in that word minus one, clipped to zero. Every shifted predecessor word ends before j−7. Thus its outgoing vector can be compared to the old one before any current or later payment. For every load, width, j and first potential slot f, compare three nonnegative vectors separately.

* A is the prefix without spacing restrictions.
* D is the prefix with the restricted suffix of earlier payments disabled.
* A−D represents the prefixes with a forbidden earlier payment already selected.

The branch A−D when continued contains one term for A−D with unrestricted continuation and a second for D with a later forbidden payment. E continues from D. All continuation weights are nonnegative in the expanded positive model. Therefore a componentwise bound by the maximum of the three ratios carries over to the complete positive model. This argument uses the same marking convention and the same orientation throughout. `Ratios.py` checks the prefix vectors numerically, `High.py` separates the mixed bill from the no-middle bill. The mixed uplift before further changes is at most 3.503678 ordinary and 1.615734 pinned interior in this arithmetic. Do not apply the premium to a different residual model without comparing its prefix vectors.

## Exit-sensitive later prices

For a marker at t,c the new local fee can exceed the old one only at an unassigned departure at u=t+c−10 with original span 11. The corresponding endpoint is u+11, including c=0 for a right marker. As the free suffix v varies, the old/new inverse probabilities are controlled by floor(2^(11+v)/2049) and floor(2^(10+v)/2049), with values below one replaced by one. Their ratio is at most three. For a fixed label the endpoint increases strictly on successive repairs by Traffic.markOrder. Each scan erases a used label. Thus one unassigned departure can incur at most one such factor. To formalize this payment the backward induction must carry the already consumed (label,endpoint) keys in the actual mark list and drop the spent factor when extending the list. Merely multiplying relaxed independent scalar rows first would lose this property.

For e leavers at a slot and λ≥1, the positive expansion

    λ^max(0,e−1) = λ^e / λ + (1−1/λ) 1[e=0]

is applied before taking tensor powers. `Tilt.py` expands only unforced slots. A forced silence always has e=0. The no-middle calculation weights u from j through 34, since a post marker has t≥j+10 and endpoint at most 45. For all direct post words subtract the zero-price replay at the high multiplier and restore it at multiplier one. This correction is exact for the ordinary component. For independent interior maxima the difference of maxima is only a proxy. The conservative column charges the full interior increase. `Accounting.csv` gives +38.301041 ordinary and +14.910061 conservative pinned interior on the uniform cap-two branch. It excludes any excess cost in the mixed branch.

## Credit separation

`Ordinary.csv` reproduces the selected published calculation via LagStride.components. The gross reference of 1974.685016 is reduced by 249.401877 for post adjustments, 103.434255 for isolated middle, 24.498617 for the supported mixed replacement, 46.857518 for prior-only activation and 28.805696 for sole grants, giving 1521.687053 ordinary. The post adjustment includes 83.545818 for active, 117.122574 for activesingle and 48.733486 for replacing isolated early tests. The last amount is a difference of 122.339482 and 73.605997. The waived terminal tail and the repaired right ordering are already included. These credits concern distinct levels of the same replay and are not extra savings from this note.

The first cap-two comparison changes both prior fees. The earlier zero-base probes still admit grant terms, so preserving all old credits at the new rates would be unjustified. `Compat.py` uses original prior prices with the shifted-word uplift for all branches except the explicitly separated prior-only term. Only that term receives cap-two prices and its matched credit of 41.480133 ordinary (47.095716 including minimum pinned interior). The cost attached to every other unchanged positive prefix term is then at least the legacy cost. Active and activesingle are componentwise nonnegative reductions in b and g on a common nonnegative subset with no positive prior base. Under the original local rate hypotheses the unweighted reductions remain a lower estimate of the saving. This uses the fact that the excess multiplier is at least one, on the same paths and with the same eligibility rules. For a signed replacement with a larger charge on some paths, copying an unweighted credit needs a further argument on those paths. The secondary credits for early replacement, sole middle, mixed and sole grants should stay separate pending that comparison.

## Reproduction

Run from the trade2755 directory with the same aligned per-load assets as LagStride and the shared lag15 JSON files. The scripts write per-process scratch files under /tmp. Use fresh directories or names to avoid overwriting results. `Ledger` below is a shell variable.

    Ledger=Uniform2754ChainCompactWindowLedger
    export WINDOW_EXACT_LIB=/tmp/Uniform2754ChainCompactWindowExact4.so
    export WINDOW_TENSOR_LIB=/tmp/Uniform2754ChainCompactWindowTensor2.so
    export WINDOW_DRAW_LIB=/tmp/Uniform2754ChainCompactWindowDraw.so
    export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
    export WINDOW_REPEAT_MARKERS=1 WINDOW_REPEAT_ORDINARY=1
    for task in Slack Credit; do
      for cap in -1 2; do
        python3 -B "${Ledger}Grid.py" "$task" "$cap" {4..28} > "/tmp/LedgerGrid-$task-$cap.log"
      done
    done
    python3 -B "${Ledger}Comparison.py" /tmp "${Ledger}ComparisonGrid.csv" --grid
    python3 -B "${Ledger}Ratios.py" {4..28} > /tmp/LedgerRatios-v1.txt
    python3 -B "${Ledger}High.py" /tmp/LedgerRatios-v1.txt {4..28} > /tmp/LedgerHigh-v1.txt
    python3 -B "${Ledger}TiltSweep.py" /tmp/LedgerTilt-v1 {4..28}
    python3 -B "${Ledger}Accounting.py" /tmp "${Ledger}Accounting.csv"
    python3 -B "${Ledger}Ordinary.py" "${Ledger}Ordinary.csv" {4..28}
    python3 -B "${Ledger}CompatSweep.py" /tmp/LedgerCompat-v2 {4..28}
    python3 -B "${Ledger}Bill.py" /tmp "${Ledger}Bill.csv"
