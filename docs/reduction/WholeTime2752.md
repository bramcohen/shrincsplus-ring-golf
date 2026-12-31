# Launch sensitivity on the integrated inventory

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WT6 | model, high | astra-w20 | WholeTime2752.py live, flat | 0 | 0 incremental | 67676.08 total |
| WT7 | model, high | astra-w20 | same, empirical | 0 | 0 incremental | 76768.17 total |

These replace the TR6 or TR7 calculation at WB360. Keep all
parent trade prices once. No additional launch deduction.
Both take the 56804.815242 fixed charge from NonceTimeSplit2752
at 03b21c12e8. They assume the four-root signer bypasses except
four restorations, LC and all the WB360 edits. No estimate here
covers new fixed work beyond the parent charge or final replay.

## Which jobs change

Run WholeTime2752.py exactly like WholeBundles2752.py --shard.
The original 10004 residual jobs reproduce the TR6 and TR7
totals at 517 to rounding. The integrated graph excludes 227
of the 7485 residual S names. Count the 599 bridge names and
four signer restorations. This gives 10380 residual names
before splitting. The 1086 fixed S and 586 Walk names remain
under the fixed allocation, including the Walk 6000 s scenario.
This assumption requires verification. The 23 extra parts are
launches in the 360 count. Assume unchanged aggregate body work.

Use the same minimum signer CPU rule and component clipping as
NonceTimeRank and NonceTimeSplit. There are 1442 observations
totaling 6026.24 user and 9099.86 system seconds. At 3.00 user
and 6.40 system per launch let D be the sum of clipped user and
system excesses. Add 360 times 9.40 to the fixed charge plus D.
WT6 adds 8938 times 0.58 s, the original median proxy. WT7
instead adds 8938 times D/1442. The lower WT7 compared with
TR7 reflects both deletion and a change in sample composition.
Do not claim this extrapolation difference as measured savings.

| Launches | WT6 | WT7 | Optimal WT7 | Optimal user, system |
|---:|---:|---:|---:|---|
| 360 | 67676.08 | 76768.17 | 67233.59 | 8.00, 8.05 |
| 378 | 67845.28 | 76937.37 | 67521.76 | 7.89, 8.02 |

At 95% utilization and 360 launches, budget left per unknown
body is 0.6610 s **before** replay. Interpolating from flat
toward empirical prices exhausts the budget just 7.96% along
that interval. Even zero launches at the same fixed launch
price cannot save the full 4768.17 s empirical overrun at
perfect utilization. Reducing 360 launches to zero saves only
3384 s under that rule.

As in NonceTimeSplit the optimum of each convex clipped cost
is the descending observation at zero-based index
floor(launches × 1442 / 10380). The minimized cost is monotone
in launches. With separate freshly optimized prices the last
feasible counts are 433 at 68400 and 685 at 72000. The actual
prices need not be near those optima. This changes the earlier
383 and 586 thresholds only for this specific inventory.
