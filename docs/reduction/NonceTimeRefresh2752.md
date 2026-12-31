# Refresh the residual sample on WB360

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.TR8 | 2 | astra-w22 | high | pooled retained sample | 0 | 0 | 70663.41 / 71766.52 |
| W22.TR9 | 2 | astra-w22 | high | five separate families | 0 | 0 | 70374.33 / 71477.44 |
| W22.TR10 | 2 | astra-w22 | high | optimistic sixth group | 0 | 0 | 67766.11 / 68869.22 |

Each pair gives C56 then C60. These are alternative totals on the
priced inventory only. Keep parent resource deltas. No new cuts.
Run `python3 -I -B docs/reduction/scripts/NonceTimeRefresh2752.py`
with the four NonceTimeRank2752.py arguments then WB.360.tsv
from WholeShards2752 at d1f75214f. The script checks the digest.

## Update before extrapolating

Start with TR7 at 03b21c12e. Use PC 30452.08, H221 after two
hypothetical shared passes 9023, verifier batch 332.46716,
360 launches at 9.40 and the new Section 6 rollup C56 or C60
from LowBillClock2752 at 6b42a351c. This costs 55047.195204
or 56150.302460 CPU seconds before residual bodies. C56 and C60
already incorporate the applicable T4 and T10 decisions.
Restore 2600 if the rate walks cannot be shared.

Match WB360 by original name. Of 10004 residuals, 227 disappear,
all G9.4. Among these, 131 observed bodies cost 722.27 CPU seconds
after separately deducting 3 user and 6.40 system per launch and
clipping each coordinate at zero. The remaining 1442 observed
bodies cost 2303.22, leaving 8335 untimed in the 9777 retained.
TR8 uses 2303.22 / 1442 per untimed file. Its total body estimate
is 15616.21 instead of 19241.58 in TR7. Only 722.27 of the
difference has direct sample support. Do not deduct T13 again.

## Measured residual body order

| Family | Retained | Observed | Observed CPU s | Mean per observation | Family estimate |
|---|---:|---:|---:|---:|---:|
| Four signer roots | 2019 | 452 | 922.91 | 2.0418 | 4122.47 |
| G9.4 | 468 | 251 | 591.30 | 2.3558 | 1102.50 |
| G9.7 | 678 | 282 | 264.38 | 0.9375 | 635.64 |
| G9.8 | 3386 | 164 | 216.61 | 1.3208 | 4472.20 |
| G9.6 | 153 | 111 | 181.52 | 1.6353 | 250.20 |
| Remaining families | 3073 | 182 | 126.50 | 0.6951 | 2135.90 |

TR10 sums the final column with full precision. It assumes
182 observations represent all remaining families, including
zero of 756 rim names and four of 1287 G9.5 names. TR9 retains
the first five projections and prices the other 2891 untimed
names at the TR8 rate. G9.8 alone has 3222 untimed names.
A half-second error in that mean shifts the forecast by 1611 s.
No estimate here establishes representative sampling.

## Decision at 96.09% utilization

The WB360 weighted scheduling proxy permits 69184.80 CPU seconds.
TR8 exceeds this by 1478.61 or 2581.72. TR9 exceeds it by
1189.53 or 2292.64. Even TR10 leaves only 1418.69 or 315.58
before omitted costs. Check utilization again with revised weights.

WB360 includes 2298 names outside this residual intersection.
Some are already priced in fixed work. In particular do not
charge all 2298 at an empirical rate. Reconcile the 599 extra
bridges, four signer restorations, new Walk sources and split
overheads with suppliers before relying on any margin. Also
allow for missing scalar C, replay and any separate G6.3 bill.
This is a model of a conditional package. No gate pass follows.
