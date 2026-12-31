# CPU ranking for the first 350 Int3m and Int3n modules

At 18:03 UTC on 31 December the two integration jobs had 350
distinct fresh successful modules with 129 measured twice. The top
ten account for 2,684.10 of 8,088.27 CPU seconds. The top thirty
account for 3,875.51 seconds. These totals use user plus system time
and give each module one vote. They exclude cached work, failed
attempts and load slot waits outside the timed process. They do not
measure the full route or predict the two-CPU schedule.

Use the jobs and artifact checks in [ReaderRouteTime2752](ReaderRouteTime2752.md).
Sort the successful data in `ReaderRouteFresh2752.py` by decreasing
mean CPU per module and break ties by module name. The table uses the
same per-module arithmetic mean for real time. Later runs can change
the ranking. The two log sets contain no separate kernel timing.
In particular, the time spent in a proof that requests kernel reduction
cannot be identified with the cost of the final declaration check.

| Rank | Module | CPU seconds | Real seconds | Samples |
|---:|---|---:|---:|---:|
| 1 | Uniform2754PairedHighGen | 1105.93 | 1229.43 | 2 |
| 2 | Uniform2754PairedHighMediumGen | 272.97 | 301.04 | 2 |
| 3 | Uniform2754PairedHighStep3 | 167.68 | 244.76 | 2 |
| 4 | Uniform2754PairedHighStep4 | 164.85 | 238.25 | 2 |
| 5 | Uniform2754PairedHighStep2 | 162.98 | 230.74 | 2 |
| 6 | Uniform2754PairedHighStep7 | 162.50 | 239.56 | 2 |
| 7 | Uniform2754PairedHighStep9 | 162.30 | 214.34 | 2 |
| 8 | Uniform2754PairedHighStep8 | 161.93 | 223.22 | 2 |
| 9 | Uniform2754PairedHighStep6 | 161.59 | 233.96 | 2 |
| 10 | Uniform2754PairedHighStep5 | 161.37 | 228.58 | 2 |
| 11 | Uniform2754PairedHighStepU64 | 113.57 | 164.86 | 2 |
| 12 | Uniform2754ChainCompactHighQ44Packed2752 | 95.01 | 133.91 | 2 |
| 13 | Uniform2754PairedHighStepU32 | 89.61 | 143.88 | 2 |
| 14 | Uniform2754PairedHighStepU16 | 77.96 | 120.81 | 2 |
| 15 | Uniform2754ChainCompactHighQ34Packed2752 | 63.53 | 99.65 | 2 |
| 16 | Uniform2754PairedHighS10K9 | 61.82 | 119.09 | 2 |
| 17 | Uniform2754ChainCompactHighQ30Packed2752 | 57.73 | 92.75 | 2 |
| 18 | Uniform2754PairedHighS10K24 | 50.73 | 91.04 | 2 |
| 19 | Uniform2754PairedHighMediumStep4 | 49.60 | 84.11 | 2 |
| 20 | Uniform2754PairedHighMediumStep6 | 49.17 | 96.78 | 2 |
| 21 | Uniform2754PairedHighMediumStep2 | 48.71 | 84.63 | 2 |
| 22 | Uniform2754PairedHighMediumStep8 | 48.66 | 83.47 | 2 |
| 23 | Uniform2754PairedHighMediumStep7 | 48.64 | 88.37 | 2 |
| 24 | Uniform2754PairedHighMediumStep5 | 48.62 | 89.87 | 2 |
| 25 | Uniform2754PairedHighMediumStep10 | 48.59 | 102.19 | 2 |
| 26 | Uniform2754PairedHighQ34B10K5Packed2752 | 48.42 | 90.38 | 1 |
| 27 | Uniform2754PairedHighMediumStep3 | 48.39 | 89.82 | 2 |
| 28 | Uniform2754PairedHighQ34B10K2Packed2752 | 47.62 | 79.65 | 1 |
| 29 | Uniform2754PairedHighQ34B10K4Packed2752 | 47.60 | 88.66 | 1 |
| 30 | Uniform2754PairedHighMediumStep9 | 47.41 | 76.25 | 2 |

## Paired timing probes

Use `d567274d446ca8cf5e1454e2cc4c305627e170eb`. Select the top ten
modules above. In each, insert one command after the imports, first
`set_option debug.skipKernelTC false`, then in a second revision
`set_option debug.skipKernelTC true`. This makes both sources distinct
from the original cache entry. Check all other source bytes for identity.
Use separate queue jobs with the same ten probe names. These revisions
serve only for timing. Keep kernel checking enabled for proof validation.

Require both successful artifacts and fresh timings per pair. Measure
the observed CPU fraction as (false CPU minus true CPU) divided by
false CPU when the denominator is positive. Retain negative results
as evidence of variability. Compare with the two existing default
runs for scale. This measures the effect of the option, including
any downstream changes in elaboration. It cannot isolate internal
kernel calls or support assigning the same fraction to other files.

This updates W21.203. No source, time or price savings are claimed.
