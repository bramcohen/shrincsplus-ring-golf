# A test for the import savings needed to fit

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.TR6 | 2 | astra-w22 | high | coordinate medians | 0 | 0 | 69580.09 total |
| W22.TR7 | 2 | astra-w22 | high | empirical distribution | 0 | 0 | 80906.19 total |

Alternative sensitivities to TR5 at 813b2db09, with its parent
cuts and their costs. Neither is measured savings. Run
`scripts/NonceTimeSplit2752.py` with python3 -I -B and the
four arguments of NonceTimeRank2752.py at da60e4f09.

## Separate removable user and system time

Use 56804.815242 CPU seconds for fixed work after the TR5 cuts.
Assume a launch costs a user and b system CPU seconds, shared
perfectly within each bundle. For N launches add N(a+b) plus
the sum over residual modules of

    max(0,user−a) + max(0,system−b).

Clipping separately prevents expensive arithmetic from paying
for missing system time or conversely. These assumptions require
a pilot comparing a bundle with its constituents. Include the
cost of importing its union of dependencies. Measure the final
consumer too. High system time alone cannot identify imports.

TR6 inserts 8431 copies of the two measured marginal medians,
3.58 user and 6.40 system, into the 1573 observations. TR7
instead weights each observation by 10004/1573, preserving the
observed tail. This could overprice the unobserved names if
the measured sample overrepresents expensive arithmetic.
TR6 excludes any such tail from all missing bodies.

| Launches | a | b | TR6 | TR7 |
|---:|---:|---:|---:|---:|
| 517 | 2.99 | 6.10 | 72314.07 | 82530.74 |
| 517 | 3.00 | 6.40 | 69580.09 | 80906.19 |
| 517 | 3.58 | 6.40 | 64339.80 | 77071.09 |
| 783 | 3.00 | 6.40 | 72080.49 | 83406.59 |
| 783 | 3.58 | 6.40 | 66994.48 | 79725.77 |

The first row takes component medians from the 45 smallest
source sizes out of the 452 timed signer names. Use the
manifest sizes of the actual signer blobs. The R sizes can
be different revisions. Even the smallest signer file,
SignLogCapSeeded2752 at 264 bytes, has a definition. Its
2.97 user and 6.48 system time includes elaboration and export.
In G9.4 the smallest decile costs a median 13.365 user seconds,
so size alone is particularly unsafe as a startup proxy.

At b=6.4 the smallest a to fit TR6 with 517 launches is about
2.742 for perfect overlap or 3.128 at 95% utilization.
With 783 launches these increase to 3.009 and 3.416.
For a ≤ 3.58 the 8431 median copies alone make the cost
strictly decreasing in a since N < 8431, justifying bisection.

## Best possible launch price within TR7

For one coordinate with observations v and weight w=10004/1573,
minimize Nq + w·Σ max(0,v−q) over q≥0. Between distinct values
the slope is N minus w times the count above q. A minimum occurs
at descending index floor(N/w), zero based, also for ties.
Apply independently to both coordinates. The resulting minimum
is nondecreasing in N since every candidate price is nonnegative.

At 517 launches even the theoretical optimum costs 70845.39,
using 9.20 user and 7.84 system per launch. These prices would
erase all user work on most files and are implausibly generous.
At 783 the minimum is 75005.07. Searching all N up to 1000
gives these necessary ceilings within this model.

| Budget for this inventory | Maximum residual launches |
|---|---:|
| 72000 CPU s | 586 |
| 68400 at 95% utilization | 383 |
| 69151.138 after moving to 60 lanes | 422 |

For example 383 allows only 266 after the 117 signer windows.
The 7985 other names then need an average above 30 per bundle,
before allowing for order or peak memory. At 517 the 60-lane
case fails even at optimal prices. To improve TR7, prioritize
checking the untimed population for redundant files and cheap
families. Raising the assumed import saving alone cannot rescue
the 783-launch route. These ceilings exclude extra suppliers
and replay. They do not bound an actual new package.
