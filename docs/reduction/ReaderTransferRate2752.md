# Testing reader CPU per byte on distinct module names

W21.96 concerns the written-file body component of FullScope
at 077168a8b. Launches, measured charges, paper rows, peak
and serial phases stay fixed. Use the frozen refs and new
extracts from that note. Run python3 -I -B
docs/reduction/scripts/ReaderTransferRate2752.py with their
directory. The script verifies both digests.

## Disjoint reference test

Given class R references with d declarations per module,
set a = 9.4/(16 median d). Set b to the rounded median
stripped bytes per declaration and t to the median clipped
seconds per declaration. The written-file body rate is
(round(t+a,3) − a)/b. The full 188 references give
0.25214947 s per stripped KB. The measured R files in
the new inventory share 82 blobs with those references.
Remove every reference with a module name in that measured
R set, including different blobs. The remaining 105 give
0.27362385 s per stripped KB. Neither fit contains any
Uniform2754ChainWarm names.

| Measured cohort | Files | Stripped B | Observed body s | Full fit s | Reduced fit s |
|---|---:|---:|---:|---:|---:|
| R | 83 | 353431 | 84.550 | 89.117 | 96.707 |
| WarmProofTrace | 66 | 251242 | 74.645 | 63.351 | 68.746 |
| All Warm | 96 | 363674 | 1083.430 | 91.700 | 99.510 |

Here Warm denotes the Uniform2754ChainWarm prefix in X and
WarmProofTrace its Uniform2754ChainWarmProofTrace subset.
The reduced fit overpredicts the R body by 12.157 seconds.
The full fit underpredicts the disjoint trace cohort by
11.294 seconds. Combining these cohorts would obscure
the opposite signed errors.

## Why the prefix matters

The 30 measured nontrace Warm files consume 1008.785 seconds
on 112432 B, yet only two untimed Warm files lie outside
Trace. Of 1618519 untimed Warm bytes, 1601697 belong to
the 401 Trace files. Extrapolating the pooled Warm ratio
to the entire family would add 4413.66 CPU seconds despite
this composition shift. Leave both other files unchanged
pending their own evidence.

As a sensitivity apply each measured cohort total per byte
to the corresponding untimed subset. In R the difference
on 1034594 B is −13.370 seconds. In Trace the difference
on 1601697 B is +72.004 seconds. Compute before rounding
for a combined +58.633 CPU seconds with no byte or μG change.
These are associations across measured files. An individual
untimed module may differ substantially. This updates only
the written and support proxy, disjoint from the paper-only
W21.95 sensitivity.
