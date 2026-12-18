# Shared history calculation

The smaller schedule projects **330.259 μG remaining**. This replaces the 1,798.639720 μG history item with 1,987.825509 μG. It spends 189.186 μG of the 519.445 μG forecast. Both scenarios exclude the mixed pilot and the late saving. These are alternatives and cannot be added.

| Schedule | History cost in μG | Remaining μG | Running sum updates |
|---|---:|---:|---:|
| Previous rounded grid | 1,840.406493 | 477.678 | 5,354,046,738 |
| Share both sides even at lengths 7–9 | 2,170.171509 | 147.913 | 270,406,832 |
| Keep sides separate for 7–9 and use 32 starts there | 1,987.825509 | 330.259 | 268,857,440 |

The last row uses 116 sets of parameters and 11,115,028 tile weights. The 42,335,156 stored row results exclude roots. At the previous 189 μs per update this would take 14.1 CPU-hours just for this recurrence. Direct literals for every price would still exceed the source limit. A compact way to calculate tile weights and a faster recurrence remain necessary. Timing is an extrapolation from the [pilot](Uniform2754ChainRepairThroughput.md).

## Why ranges can share work

For a group of lengths L through H fix a common central width G ≤ L and start group. The allowed gap g is between L−1 and H inclusive. At tile left endpoint a start summing at max(0,a−H), which includes all allowed predecessors. Round max(0,a−(L−1)) up to the next multiple of 8 or 16, leaving aligned values unchanged. This is the common prior cutoff. Cap it by the predecessor's own right endpoint. All charges are nonnegative, so increasing the summation range is safe. [SharedBand.output](Uniform2754ChainRepairSharedBand.lean) proves this for either stride given the row inequalities. It uses a cut increased by g so that subtraction of g yields the same rounded cutoff for every gap.

Within each start group the tile price is maximized over both central offsets, from floor((L−G)/2) through ceil((H−G)/2), including all intermediate positions. A single side vector P then serves all lengths in that group. Each length l still uses its own sum of P[y] P[2048−l−y]. At lengths 7, 8 and 9 we instead use [separate passes](Uniform2754ChainRepairCluster.py) with exact g values and octet rounding. This lets us double the number of starts per group at those lengths. Four prices remain per rate, including zero. One occupancy bound at length 58 covers the entire tail, at an estimated cost of 0.725 μG. The 64 slot holds this charge and 58–63 are zero.

## Reproduction

Use an archive from Cluster.py with --round8 and the same loss directory as Trim. Both output directories must be fresh.

```sh
python3 -B Uniform2754ChainRepairFold.py /tmp/sharedGrid /tmp/ageRound16
python3 -B Uniform2754ChainRepairFoldPrice.py /tmp/sharedGrid /tmp/ageMix/lossfull /tmp/sharedCost
diff Uniform2754ChainRepairFoldRows.csv /tmp/sharedCost/menuvisit5_28_32_36_40.csv
sed 's/Round8/Shared/g' Uniform2754ChainRepairMixBudget.py >/tmp/sharedBudget.py
python3 -B /tmp/sharedBudget.py Uniform2754ChainRepairFoldRows.csv /tmp/sharedPlan.lean --round8
diff Uniform2754ChainRepairFoldPlan.lean /tmp/sharedPlan.lean
```

The [129-row total](Uniform2754ChainRepairFoldPlan.lean) is 501,754,277 ticks above the fixed reference of 1,582,594,199 ticks. It certifies the sum of supplied integers. The floating-point generator, per-tile bounds, executable recurrence, cutoff, and physical source inequalities need independent justification. The two runs of the grid generator produced identical long and short input tables.

