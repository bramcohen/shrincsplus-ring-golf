# Paired build CPU measurements for the ten heaviest early modules

The effect differs sharply by family. The two generators together use
10.98 more CPU seconds in the timing run with the final kernel check
skipped. The eight step proofs become cheaper to build. This does not
remove the comparator replay cost. Neither group supplies a general
discount for the route.

All names start with Uniform2754PairedHigh. CPU and real columns are
seconds. The last two columns give maximum resident set size in bytes.
The m and n columns are the two ordinary runs with the default settings.
Each group row sums times and takes the largest peak in the group.
The observed fraction is one minus true CPU divided by false CPU,
using the totals for group rows.

| Module | m CPU | n CPU | false CPU | true CPU | Fraction | false real | true real | false RSS | true RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Gen | 1049.31 | 1162.55 | 976.37 | 999.17 | -2.34% | 1015.47 | 1045.47 | 6458802176 | 6446645248 |
| MediumGen | 260.64 | 285.29 | 243.71 | 231.89 | 4.85% | 265.51 | 251.39 | 6448857088 | 6449414144 |
| Step2 | 162.30 | 163.66 | 148.78 | 9.38 | 93.70% | 173.59 | 47.33 | 11272208384 | 6585729024 |
| Step3 | 169.09 | 166.27 | 148.27 | 9.05 | 93.90% | 191.78 | 37.26 | 11385552896 | 6584467456 |
| Step4 | 165.88 | 163.83 | 142.22 | 9.25 | 93.50% | 179.07 | 41.98 | 12134744064 | 6585761792 |
| Step5 | 161.02 | 161.72 | 147.27 | 9.45 | 93.58% | 169.58 | 47.02 | 12146147328 | 6585483264 |
| Step6 | 161.22 | 161.97 | 149.16 | 9.38 | 93.71% | 186.32 | 48.55 | 12158402560 | 6586073088 |
| Step7 | 160.94 | 164.06 | 147.96 | 9.69 | 93.45% | 185.73 | 49.26 | 12531236864 | 6585810944 |
| Step8 | 162.33 | 161.52 | 145.63 | 9.70 | 93.34% | 176.47 | 43.47 | 12397854720 | 6585106432 |
| Step9 | 163.22 | 161.38 | 142.59 | 9.32 | 93.46% | 175.23 | 24.37 | 12382896128 | 6572883968 |
| Generators | 1309.95 | 1447.84 | 1220.08 | 1231.06 | -0.90% | 1280.98 | 1296.86 | 6458802176 | 6449414144 |
| Steps | 1306.00 | 1304.41 | 1171.88 | 75.22 | 93.58% | 1437.77 | 339.24 | 12531236864 | 6586073088 |
| Overall | 2615.95 | 2752.25 | 2391.96 | 1306.28 | 45.39% | 2718.75 | 1636.10 | 12531236864 | 6586073088 |

## Provenance

Use the fixed ranking in ReaderKernelTiming2752.md at b996e76f37,
based on 350 distinct successful modules as of 18:03 UTC on 31 December.
Match the same ten names in each of the following queue jobs.

| Job | Source revision |
|---|---|
| P-20261231T153250-primary-int3m | d567274d446ca8cf5e1454e2cc4c305627e170eb |
| P-20261231T153250-primary-int3n | d567274d446ca8cf5e1454e2cc4c305627e170eb |
| P-20261231T180601-primary-ktcfalse | 0979067e795819f57efaa1ffc1c22e8c664cfaba |
| P-20261231T180601-primary-ktctrue | 0421b51ebd20710a6d2f2cdcf41a5bd733cf438a |

Require a fresh build entry, no failure record, one timed log with
one memory peak, an olean and a trace matching that manifest. Match
the file to both its manifest SHA256 and its committed source. Removing
the single debug.skipKernelTC setting from either probe must recover
the corresponding default source byte for byte. Sum user and system
seconds. Times include process startup and can overlap across modules.

Every explicit false CPU measurement is below both corresponding default
measurements. Those default checks cover the same proof text and show
how load and run conditions can change the result. A negative fraction
stays negative. The experiment does not isolate individual internal
calls or measure the cost of replay. The true run is for timing only.
W21.203 retains zero savings pending end-to-end evidence.
