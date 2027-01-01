# Sensitivity of the six reader rates to individual builds

W21.98 applies to the operation model in 552d8ff54. W21.95
instead tested the earlier declaration model. Never apply
both changes to the same paper rows.

Reconstruct every stage 4 byte and CPU tag in sections
1, 2, 4, 5, 8 and 9 from the W21.92 sample and layout TSVs.
Fix each row's printed operation and unit count. Assembly
is Wire. Recompute the unit rates after omitting one job
or one module, then round each row as in FullScope2752.
For Cache use gross CPU. For the other groups sum clipped
CPU and add 9.4/16 per retained file before dividing by
the remaining theorem count. The omission affects no
written-file price, launch policy, serial fraction or μG.
Run python3 -I -B docs/reduction/scripts/ReaderJobRates2752.py.

| Class | Rows | Full bytes | Full CPU s |
|---|---:|---:|---:|
| Wire | 503 | 649136 | 182.060 |
| Cache | 2 | 552 | 0.552 |
| Compare | 196 | 126389 | 57.991 |
| Count | 201 | 128181 | 81.672 |
| Law | 110 | 144360 | 83.128 |
| Read | 385 | 263980 | 145.646 |
| All | 1397 | 1312598 | 551.049 |

## Build omissions

All timestamps belong to 20261230. Shared queue conditions
may correlate files within one job. Omit them together.

| Job suffix | New B | New CPU s |
|---|---:|---:|
| T005403 | 1378448 | 587.202 |
| T011552 | Cache empty | undefined |
| T013308 | 1363392 | 592.231 |
| T014650 | 1301079 | 479.427 |
| T032701 | 1356118 | 717.062 |
| T032918 | Wire empty | undefined |
| T171115 | 1296149 | 584.980 |

Removing all members of an operation leaves no empirical
rate. Do not set those rows to zero. Wire is material
because it contributes roughly half the reader estimate
in bytes. The first reference to add for better coverage
would be another independent record assembly build.

The largest time shift is T032701, just ReaderTicket.
It supplies 12 of 20 Read theorems and 0.44 of 4.76 clipped
seconds. Removing it moves Read from 7.11/20 to
(4.32 + 3·9.4/16)/8 seconds per theorem. This costs 166.013
CPU seconds and 43520 B across the affected paper rows.
Use this joint scenario for W21.98. It models a calibration
risk, with no reason to discard a valid measured file.

For comparison, among all 24 single-file omissions
FibreLaw gives the smallest size 1281600 B and Route gives
the largest 1391594 B. MarkerQuery gives the smallest time
505.069 s and Ticket the largest 717.062 s. The byte and
time endpoints refer to different fits. These are finite
sensitivity tests without a probabilistic interpretation.
