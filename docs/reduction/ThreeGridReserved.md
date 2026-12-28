# Reserving return words in the pilot

Use row 10, j=27, width 16, the [seven changes](ThreeGridChanges.md) and the same scale 1/2 policy as [Pairs](ThreeGridPairs.md). Run `python3 -I -B docs/reduction/scripts/three_grid_reserved.py` with the Pairs toolchain. The paper upper is **27793996037 ticks** (6.471294 μG rounded up). This still exceeds the individual booking of 9245999665 ticks. It does not decide feasibility.

## Selected witnesses

Write σᵢ for one minus twice target bit i. At a selected inner for i=v−1 we have twice the relative site at v equal to σᵢ. For the singleton visit and singleton send this requires σᵥ=σᵢ. For alignment entry and silent unit release it requires σᵥ=−σᵢ. First fix the retained paths, including their kinds and exactly one inner choice per selected date. Use target-independent bounds on the other factors, including the named appointments. These sign constraints are on distinct edges of a path. For each component its first sign is free and the rest are determined. Thus target averaging costs a factor 1/2 per selection. Only now enlarge single selections to nonempty subsets with their positive weights as in Pairs. The rank tests and failure flags are unchanged.

The selected outer has a different label, at most thirteen choices. Charge each selection

    (13/2) · p(v) · m(v)

where p is 1/1920 through v=10, 1/1024 through 16 and 1/512 thereafter. Use m=4 throughout.

Indeed the first required outer after a retained release needs nine steps. At gap nine from a unit release the extreme difference ±1023 requires the opposite last target bit from that required for twice the difference to equal 3σᵢ modulo 2049. A double-unit release first occurs at site 8. Thus through 10 only the different-owner bound is needed, and through 16 a returning label needs ten steps. Further selected outers before the next retained appointment each cost at most 1/512. The first multiplier four already pays any increase to at most 1/512 from a positive appointment cap of at least 1/2048. Later insertions have p·m ≥ 1/512. The geometric zeros still apply to the whole interval. After 20 no subsequent alias, marker or outer can occur by 29. For a final selected outer the active ending costs 1/512 and the multiplier four suffices. If an unselected last outer follows a selected one, use the first multiplier four on its site probability relative to the unselected allowance. These are bounds at fixed chosen sites, before summing witness identities.

## Scheduling

An activation in word d uses an alias at v in [d−1,d+3]. A release in that word at u=d+i+1, i=0…3, cannot activate in the next word. The next alias requires gap ten from radius one or nine from radius two. At release choose its next activation word from d+8, d+12 or later (including never). Charge the following factors over the usual different-owner base at the future alias.

| Radius | d+8 by slot | d+12 by slot |
|---|---|---|
| 1 | 2,0,0,0 | 2,2,2,2 |
| 2 | 4,4,0,0 | 2,4,4,4 |

These follow by intersecting the alias window with the minimum gap and using the worst remaining site density. From d+16 the gap is at least eleven. A scheduled label must activate once in the indicated word. Its identity has already been chosen, so binomial choices at entry apply only to the free pool. Keep three cohorts of resting labels until they become free. At d=16 replace the d+12 option with the existing named marker option. Choose the remaining names from unscheduled eligible labels and divide by 364 as in Pairs. At 20 and 24 there are no more returns after release.

## Cold endings

The table gives the active coefficient per lane, before charging an unselected final outer. Use the site u of the last retained release. The optional idle branch costs one. Keep the named accounts separate.

| u | A | B | C |
|---|---:|---:|---:|
| unused or through 16 | 1/2048 | 1/2048 | 1/2048 |
| 17…20 | 1/512 | 1/1024 | 1/1024 |
| 21…23 | 1/512 | 1/512 | 1/1536 |
| 24…28 | 0 | 1/512 | 1/512 |

The fresh peak suffices through 18. For 19…23 with no later outer, copy the target turns from u to 28. The relative difference doubles at each step from ±1 or ±2. Through site 27 its magnitude is at most 512, so the suffix adds no flags or inner coverage. At 28 it remains nonzero. All prefixes in a maximizing site and suffix fiber at u therefore admit this same continuation with the prescribed record, including negative inner tests. They give a single fiber at 28 with at least the same multiplicity. Hence massAt 28 ≥ massAt u / 2^(28−u), and departAt takes gone even at equality. The [discount](../../src/Uniform2754ChainRepairPhysicalDiscount.lean) divides its 1/512 charge by three whenever u+12 is at most the lane's earliest site (32 for B and 36 for C). At 24…28 apply the A exclusion.

For the oldest pool add respectively 15, 12 and 28/3 units of 1/(2048·512) to A, B and C. For an unselected last outer at site v multiply the site cap by the grade-zero fee 1/512, discounted by three when v+12 is at most the earliest lane date. For unused labels sum the different-owner caps on 7…27. For each release u=1…16 sum from u+9 through 27 with weights 4, 2, 1, 1, … in units of 1/2048. The script checks these three bounds. At 17…20 only gaps nine and ten can contribute, so add 3/(1024·512). Later releases cannot reach an outer. See [Old](ThreeGridOld.md) for the distinction between released and unused helpers. The suffix calculation assigns ordinary colors recursively, then splits the active named labels between B and C with their binomial multiplicity. Multiply by the factorial of each final lane count once and use the first-word admission test for the named B count. All positive mesh roundings are upwards.

## Sensitivity only

Append `--rates` to replace reservations by the [two cohort multipliers](ThreeGridReturn.md) in the original Pairs recurrence. The last column deletes active options from the oldest pool at the cut. Only the middle column at (4,4) follows as an upper from the coarse rate bounds.

| (X,Y) | All options, μG | Old options removed, μG |
|---|---:|---:|
| (0,0) | 4.927972 | 1.250740 |
| (1,0) | 5.387809 | 1.372788 |
| (1,1) | 6.083297 | 1.555285 |
| (2,2) | 7.476030 | 1.925593 |
| (4,4) | 11.142558 | 2.913097 |

Even zeroing both short return rates leaves this calculation above booking. Removing the old options is only a diagnostic. An unobserved helper can still be active in the continuation.

The separate `--no-excess` diagnostic changes just the fours in the scheduling table to twos. This omits the excess needed for a singleton send followed by a possible gap-nine return. The difference between the two scheduled sums includes the cost of allowing that excess anywhere in the eligible word. Do not subtract the unscheduled (2,2) run from the scheduled upper to estimate this effect.

The matched diagnostic gives 27671629950 ticks. The scheduled upper including the excess is higher by 122366087 ticks, about 0.028491 μG. See [Aging](ThreeGridAging.md) for the separate effect of retaining more mandatory lane charges in the directed comparison.
