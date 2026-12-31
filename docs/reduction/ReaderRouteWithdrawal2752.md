# Final partial measurements from int3m and int3n

Both queue records say WITHDRAWN. Only Uniform2752HeavyBillParts
among the 41 requested roots has a fresh success. SecurityClose2752
has none. These observations cannot establish correctness or end-to-end
time for the route. W21.203 takes no savings.

Use the signed return-code handling in d45f26f6cb and the source
revision d567274d446ca8cf5e1454e2cc4c305627e170eb. Process the two
P-20261231T153250-primary-int3 jobs with suffixes m and n. Require
each fresh success to have the manifest source hash, original trace,
one timing record, no nonzero return code and matching trace and
olean artifacts. No recorded timing remained unresolved.

| Job | Root count | Cached | Marked build | Successful processes | CPU s | Real s | Slot wait s | Slot held s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| m | 21 | 5748 | 2772 | 485 | 18420.75 | 33153.29 | 22540 | 16070 |
| n | 20 | 6005 | 2965 | 550 | 13012.34 | 28483.48 | 29721 | 17627 |

Sum user and system time for CPU. The slot columns sum the rounded
per-process load-slot logs. Wait precedes the timed process and held
time overlaps it. Processes can run concurrently. None of these sums
is elapsed job time.

Among 9194 distinct members, 6226 appear only as cached and 2968 are
marked build. Of these 2968, 594 have fresh successes, including 441
timed twice. The other 2374 lack fresh successes. Average each module's
measurements before summing once per name. This yields 19492.87 CPU s
and 36938.74 real s. Selecting the shorter or longer real observation
per module gives 33365.81 and 40511.67 s. Counting only measured times
on a dependency path gives 2985.17 s over 74 measured nodes on the
longest such path. The corresponding earlier experiment supplement
from int3i and int3k covers 1016 names and totals 26452.90 CPU s.
Keep that mixed sample separate.

There are 12 failed processes with return code -6, costing 2754.33 CPU
and 2413.54 real seconds outside the table. Q6Prefix failed in both
jobs. The ten other failures are WidthRun10B4, 11B5, 12B5 and 13B6
through 19B6 in job m. All eleven names have split sources in low21.
A split alone does not prove that a packed group fits.

## CPU targets at withdrawal

The ranking uses the successful module means above. Top ten sum to
4169.11 CPU s and top thirty to 7768.44 CPU s. The paired kernel
experiment used the earlier 350-module snapshot. Its effect sizes
do not transfer to the newly ranked width checks.

| Rank | Module | Mean CPU s | Mean real s | Samples |
|---:|---|---:|---:|---:|
| 1 | Uniform2754PairedHighGen | 1105.93 | 1229.43 | 2 |
| 2 | Uniform2754PairedLowWidthRun21B7Closed2752 | 495.13 | 727.87 | 1 |
| 3 | Uniform2754PairedLowWidthRun20B7Closed2752 | 433.73 | 687.57 | 1 |
| 4 | Uniform2754PairedLowWidthRun17B7Closed2752 | 413.64 | 441.48 | 1 |
| 5 | Uniform2754PairedLowWidthRun18B7Closed2752 | 340.84 | 366.49 | 1 |
| 6 | Uniform2754PairedLowWidthRun19B7Closed2752 | 330.22 | 341.53 | 1 |
| 7 | Uniform2754PairedHighMediumGen | 272.97 | 301.05 | 2 |
| 8 | Uniform2754PairedLowWidthRun22B8Closed2752 | 272.83 | 504.63 | 1 |
| 9 | Uniform2754PairedLowWidthRun16B7Closed2752 | 254.35 | 263.01 | 1 |
| 10 | Uniform2754PairedLowWidthRun12B6Closed2752 | 249.47 | 258.64 | 1 |
| 11 | Uniform2754PairedLowWidthRun21B8Closed2752 | 238.87 | 364.11 | 1 |
| 12 | Uniform2754PairedLowWidthRun10B5Closed2752 | 233.51 | 244.06 | 1 |
| 13 | Uniform2754PairedLowWidthRun20B8Closed2752 | 224.95 | 328.50 | 1 |
| 14 | Uniform2754PairedLowWidthRun11B6Closed2752 | 218.89 | 226.88 | 1 |
| 15 | Uniform2754PairedLowWidthRun15B7Closed2752 | 217.18 | 226.31 | 1 |
| 16 | Uniform2754PairedLowWidthRun14B7Closed2752 | 193.66 | 199.63 | 1 |
| 17 | Uniform2754PairedLowWidthRun13B7Closed2752 | 181.59 | 190.36 | 1 |
| 18 | Uniform2754PairedLowWidthRun17B8Closed2752 | 178.64 | 183.56 | 1 |
| 19 | Uniform2754PairedHighStep3 | 167.68 | 244.76 | 2 |
| 20 | Uniform2754PairedHighStep4 | 164.85 | 238.25 | 2 |
| 21 | Uniform2754PairedHighStep2 | 162.98 | 230.74 | 2 |
| 22 | Uniform2754PairedHighStep7 | 162.50 | 239.56 | 2 |
| 23 | Uniform2754PairedHighStep9 | 162.30 | 214.34 | 2 |
| 24 | Uniform2754PairedHighStep8 | 161.92 | 223.23 | 2 |
| 25 | Uniform2754PairedHighStep6 | 161.59 | 233.96 | 2 |
| 26 | Uniform2754PairedHighStep5 | 161.37 | 228.58 | 2 |
| 27 | Uniform2754PairedLowWidthRun19B8Closed2752 | 161.00 | 173.57 | 1 |
| 28 | Uniform2754PairedLowWidthRun10B6Closed2752 | 160.33 | 175.51 | 2 |
| 29 | Uniform2754PairedLowWidthRun18B8Closed2752 | 147.04 | 155.50 | 1 |
| 30 | Uniform2754PairedLowWidthRun11B7Closed2752 | 138.47 | 155.62 | 2 |
