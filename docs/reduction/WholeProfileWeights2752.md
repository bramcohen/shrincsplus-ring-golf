# How much of the closure resembles the pilots?

Apply [WholeProfileReport2752](WholeProfileReport2752.md) to three
schedules from WholeFrontier and WholeSerial. Use the C56 flat body
of 60640.995204 seconds, excluding launches. Partition before applying
ratios. First set aside failed C and E, then names without allocated
work, remaining mandatory singletons and remaining Product ledger
entries, in that order. The last exclusion keeps numerical certificates
out of ordinary proof estimates even if bundled. For each remaining
member use the nearest pilot by total bundle cardinality, including
other members in that count. The intervals are 1–28, 29–56 and 57 up.

| Plan | B003 | B032 | B009 | Heavy | Other Product |
|---|---:|---:|---:|---:|---:|
| WSF189 | 303.97 | 54.69 | 8326.44 | 7866.634815 | 18552.925185 |
| WSR283 | 634.82 | 188.54 | 7861.74 | 7866.634815 | 18552.925185 |
| WSR499 | 0 | 156.13 | 8445.86 | 18615.801882 | 7886.868118 |

Add 1325.22 for E as a failed placeholder and 24211.115204 unallocated
to every row. C has no separate successful charge. There are 1004
further names without individual charges. The unallocated amount is
a ledger residual with no proved correspondence to those names.
Do not cost a replacement twice if the residual already covers it.

Example for WSR283, in seconds of checking at the profiling speed,
under the ratio transfer assumption of WholeProfileReport2752,

    634.82 r003 + 188.54 r032 + 7861.74 r009
    + 7866.634815 qHeavy + 18552.925185 qProduct
    + 1325.22 qE + 24211.115204 qResidual

Replace the E term and reconcile C when successful prices arrive.
Even this coarse matching covers only 8685.10/60640.995204 ≈ 14.32%
of the flat body. Varying the four q values together by 0.1 changes
the result by 5195.5895204 seconds. The pilots cannot justify a single
closure-wide kernel fraction. The B009 assignment for groups larger
than 72 in WSF189 also extrapolates beyond the sampled sizes.

Run scripts/WholeProfileWeights2752.py with WholeSerial2752 arguments
and a fresh output stem. It checks exact vertex coverage and both body
totals. The final 21 lines give plan, class, members, flat and TR14 CPU
seconds. Their SHA256 with LF terminators is
`575fd1b8f619bdd17ce1937dff11dc5966a13da165988997865ac6f38986e0b7`.
