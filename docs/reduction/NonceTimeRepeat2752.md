# Repeated timings and a two-launch split at 20 GiB

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.TR15 | 2 | astra-w22 | high | WPP378 updated minimum sensitivity | 0 | 0 | 72082.78 / 73185.88 total |
| W22.T21 | 2 | astra-w22 | high | split WPP378 B269 | 0 | +4000 | +18.80 |

TR15 varies the observation selection in TR14. T21 replaces
T20 for the WPP378 schedule. Neither buys proof savings.

## Repeated observations

Run `python3 -I -B docs/reduction/scripts/NonceTimeRepeat2752.py JOBS MANIFEST BUILDS --shard WT_SCRIPTS add.tsv`
with the NonceTimeSpan2752 inputs. Scan the same completed
directories as WholeFresh2752 at 0e1231541, restricting to the
2152 already observed names. Require matching Git blob, successful
timing and compiled output. The script checks the digest of
5872 matching records. Source equality does not guarantee equal
prerequisites, caches or contention. This does not replace any
peak data or extend coverage.

679 names have one observation. For the other 1473, compare
minimum and maximum user plus system CPU per name. Total user
moves from 5862.97 to 7642.78, system from 8868.67 to 17470.87.
Of 10382.01 CPU seconds of spread, 8602.20 are system time.
Taking each coordinate separately, the median within-name
range is 0.71 user and 1.89 system. The median total range
is 2.34. Summing separate maxima would mix records.

Use the four family weights of TR14. Within each name retain
the whole observation selected by total CPU, breaking ties by
user, system and job name. Subtract 3 user and 6.4 system,
clipping each at zero. The first two numeric columns below
extrapolate the clipped costs. Totals include 378 launches
at 9.40 and the fixed TR14 work.

| Selection | User body | System body | C56 | C60 |
|---|---:|---:|---:|---:|
| Previous TR14 observations | 11137.64 | 6094.90 | 72448.93 | 73552.04 |
| Lowest across all matches | 10908.07 | 5958.31 | 72082.78 | 73185.88 |
| Lower median | 13101.11 | 13682.66 | 82000.17 | 83103.27 |
| Highest | 17217.72 | 32944.97 | 105379.09 | 106482.20 |

225 names get a cheaper record. Even the minimum sensitivity
still exceeds 72000 in both models. The median and maximum
cases expose possible launch variation being extrapolated as
body work. Neither is a prediction for a clean contest host.
System time counts against CPU. Only a comparison of merged
and separate builds can quantify the removable part.

## WPP378 schedule alternative

In NonceTimeSpan2752.py substitute the WPP.378.tsv digest
`c6fcc504deb01f6f743067eed27ee4809f138f7f89c5846ec06674404101afbf`
from WholePacked2752 at f3fee26a5, set cap to 20 times 2^30,
and replace the final threshold loop with

```python
split_jobs(lambda m: m == "Uniform2752FinalPProductScalarCellsE")
```

Use that TSV as the last argument. Keep TR14 prices here to
compare with T20. B269 starts with ScalarCellsA and ScalarCellsE.
The three new blocks are A, E, and the remaining suffix.
Apply the same interval-order proof and whole old peak allowance
to each block. Reprice header and RSS changes before use.

| Model | Launches | CPU | Span | Two-worker wall | Idle CPU |
|---|---:|---:|---:|---:|---:|
| Four family | 378 | 48237.82 | 16485.22 | 25889.25 | 3540.67 |
| Four family | 380 | 48256.62 | 15588.66 | 25626.05 | 2995.48 |
| Flat | 378 | 39983.08 | 13880.37 | 21619.31 | 3255.54 |
| Flat | 380 | 40001.88 | 13005.36 | 21425.29 | 2848.70 |

The two additional launches give 263.20 or 194.02 fewer
modeled wall seconds on Product excluding adapters plus
residual jobs. This excludes the unplaced work from T20.
Adding 18.80 to CPU is appropriate if adopting T21.
Do not count the isolated wall improvement on the full graph.
