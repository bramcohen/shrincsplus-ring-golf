# Area timing by length at 2752

The 56-lane comparison in AreaBlocks covers L = 9 through 36 twice.
At 339386afd, Uniform2754WorkerThreeD1Schedule2752 includes L = 7,8
also, since the forest need not cover those lengths for q > L.
Price both x choices for each. Use S = 17 and D = 2 for 7–8,
S = 20 and D = 8 for 9–16 and S = 20 and D = 16 for 17–36.
This gives 1464 side sweeps as in the schedule. A reduced schedule
requires another argument covering the omitted starts and prices.

## Row and read counts

Let N = 2049 − L, B = ceil(N/D), K = ceil(B/S).
For either side, sweep k from zero has exclusive end
min(2048,(k+1)SD) in generators/AreaForward/side_gen.py.
The aligned version in AreaSweepSuffix2752 (ad45702b1) has ends
min(N,(B−jS)D) for 0 ≤ j < K. In reverse, each group takes the
last S remaining blocks or all remaining if fewer. Hence the ends
partition the B blocks and no position changes its anchor. Sum ends
to count rows, since every group starts computing at zero.

With gap g = L−1 on the left and L on the right, define
c(i) = max(0,i−2 lowbit(i)−g), including c(0) = 0.
For an end t, the contribution of row e < t to the omitted reads is

    #{r in [c(e),e) | r ≠ 0 and c(r) ≥ c(e)}.

Indeed readRow returns zero for each such r, by its two conditionals.
No other read is dropped. Swapping the finite sums over t and e
multiplies this count by the number of ends above e. As an independent
check, the retained count when c(e)>0 is g+1 plus the bit length
of lowbit(e), by the suffix list. Otherwise retain just the seed if
e>0. The script checks this identity at each row of every lane.
Keep the original shift of every retained entry. The omitted sum
vanishes exactly, so the gather value is unchanged on corresponding
rows. Changing the ends still requires all packed guards and bills
to be validated in the new layout.

| Schedule | Sweeps | Regular rows | Aligned rows | Aligned reads | Omitted |
|---|---:|---:|---:|---:|---:|
| D8 long | 1456 | 1627136 | 1557144 | 48514048 | 10992610 |
| D16 long | 784 | 982016 | 841368 | 26186264 | 5912966 |
| Mixed long | 976 | 1166336 | 1047192 | 30623048 | 7334262 |
| Short only | 488 | 514144 | 498732 | 8257578 | 3368432 |
| Mixed all | 1464 | 1680480 | 1545924 | 38880626 | 10702694 |

Run `python3 -I -B docs/reduction/scripts/AreaMix2752.py`. The
mixed-all per-length digest is
8af7227a1e75c6fd7c61cc0c5d7b0e2cdf7127f9f7bdcd100cc3f47c19f2a6b9.

## Scenario prices

Use 10080/1627136 s per row for a D8-normalized comparison. For
aligned sparse subtract 55 μs per omitted read as in AreaSweepSuffix.
The separate 8.7 ms rate is a probe sensitivity. Neither extrapolation
is a measurement across lengths or a bound on checking time.

| Schedule | Regular s | Aligned sparse s | Aligned sparse s at 8.7 ms |
|---|---:|---:|---:|
| D8 long | 10080.00 | 9041.81 | 12942.56 |
| D16 long | 6083.52 | 4887.01 | 6994.69 |
| Mixed long | 7225.37 | 6083.90 | 8707.19 |
| Short only | 3185.09 | 2904.35 | 4153.70 |
| Mixed all | 10410.46 | 8988.25 | 12860.89 |

The old 5040 s for regular D16 assumed half as many rows. Use
6083.53 s rounded up in the 56-lane gate. The +27.15 μG is the
AreaBlocks D8 to D16 forecast only. Mixed all uses the separate
schedule with an estimated 33 μG area allowance and still needs
the row fits. At fixed schedule, alignment plus sparse reads costs
0 additional μG and +24000 B on the supplier, saving a modeled
1422.21 CPU s on mixed all. Medium proof and high timing risk.
Do not combine with Horner savings on the same reads. The four
short lanes account for 2904.35 s of the optimized model and are
a priority for any alternative proof.
