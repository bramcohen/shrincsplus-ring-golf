# Another 715 timed names on WB360

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.TR11 | 2 | astra-w22 | high | flat 0.58 | 0 | 0 | 64024.29 / 65127.39 |
| W22.TR12 | 2 | astra-w22 | high | pooled empirical | 0 | 0 | 75295.89 / 76399.00 |
| W22.TR13 | 2 | astra-w22 | high | four separate rates | 0 | 0 | 72242.77 / 73345.88 |

These alternatives replace TR8–10 and WT6/7, incorporating the
extra 603 names of WholeTime2752 at e05ab6760 and the fixed
C56 / C60 substitutions of NonceTimeRefresh2752 at 5c497794a.
Keep all parent costs once. No T13–17 deduction.

## Sample

Run `python3 -I -B docs/reduction/scripts/NonceTimeMore2752.py JOBS MANIFEST BUILDS --shard SCRIPTS`
using the WholeTime arguments and a directory with its two
scripts at e05ab6760. An optional final fresh output path records
the new samples, one line per module with total, user and system
in centiseconds and job name. Report SHA256
`ac40d6d37b37f20a758e5148e94974fa4bb27367a3178a130d062818e3ee4b4d`.

Retain all 1442 previously selected observations. Search only
the 8938 unpriced names. Of those 7518 have a source blob in the
prescribed lookup. For S use cae8a714ff before redirects. Else use
the actual object map from WholeBundles. Scan 744 completed queue
directories with timestamps before 20261231T040000. Require an
archived source with matching Git blob, olean and successful time
record. Minimize user plus system within each name. Matching
text cannot establish unchanged dependencies or build conditions.

| New observations | Count | User | System | Clipped body |
|---|---:|---:|---:|---:|
| Signer | 372 | 1784.87 | 3030.49 | 1528.73 |
| Added inventory | 326 | 1160.16 | 2015.99 | 359.32 |
| S | 11 | 42.81 | 69.89 | 12.56 |
| R | 6 | 20.46 | 37.11 | 3.92 |
| Total | 715 | 3008.30 | 5153.48 | 1904.53 |

Use max(0,user−3) + max(0,system−6.4) for the body. The
largest new bodies are TopAllowanceRows 131.14, TopAllowanceCheck
60.06, Uniform2752JoinAllocation 41.51, Top2752RecoveryConfluence
37.40, TopDeepGrid 30.88 and SignLogOwnerPrimed2752 23.50.
These are residuals at an assumed launch price. Actual system
time is included in the underlying observations.

## Reprice all 10380 residual names

| Family | Total | Observed | Body CPU s | Mean | Projection |
|---|---:|---:|---:|---:|---:|
| Signer | 2019 | 824 | 2451.64 | 2.9753 | 6007.11 |
| S | 7258 | 972 | 1383.02 | 1.4229 | 10327.12 |
| Added | 603 | 326 | 359.32 | 1.1022 | 664.63 |
| R | 500 | 35 | 13.77 | 0.3934 | 196.71 |

The 2157 observed names now cost 4207.75 body seconds. TR11
adds 8223·0.58. TR12 uses 8223·4207.75/2157 instead.
TR13 extrapolates each family separately as in the table.
All add 55047.195204 or 56150.302460 for the fixed scenarios
with 360 launches included. Neither pooled nor stratified means
are reliable if timed members differ systematically from those
missing. For example the signer sample now has several expensive
grid proofs. More measurements can increase an empirical estimate.

At 96.09% utilization TR13 still needs another 3057.97 or
4161.08 CPU seconds saved. The unmeasured mean must be at most
1.20757 or 1.07342 seconds for the whole job even before extra
suppliers and replay. The WB360 utilization itself was measured
only on scheduling proxies. New priority is the signer proof
tail, especially whether the two TopAllowance jobs remain.
